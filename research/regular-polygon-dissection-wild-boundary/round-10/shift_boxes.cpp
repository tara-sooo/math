#define main level_main
#include "level_all.cpp"
#undef main
R mul(R a,R b){W v[4]={(W)a.l*b.l,(W)a.l*b.h,(W)a.h*b.l,(W)a.h*b.h};return {fl(*min_element(v,v+4),Q),ce(*max_element(v,v+4),Q)};}R divi(R a,R b){assert(b.l>0);return {min({fl((W)a.l*Q,b.l),fl((W)a.l*Q,b.h),fl((W)a.h*Q,b.l),fl((W)a.h*Q,b.h)}),max({ce((W)a.l*Q,b.l),ce((W)a.l*Q,b.h),ce((W)a.h*Q,b.l),ce((W)a.h*Q,b.h)})};}R rat(I a,I b){return{fl((W)a*Q,b),ce((W)a*Q,b)};}R mn(R a,R b){return{min(a.l,b.l),min(a.h,b.h)};}R mx(R a,R b){return{max(a.l,b.l),max(a.h,b.h)};}
struct Pt{R x,y;};Pt pplus(Pt a,Pt b){return{add(a.x,b.x),add(a.y,b.y)};}Pt scale(Pt a,R b){return{mul(a.x,b),mul(a.y,b)};}Pt pminus(Pt a,Pt b){return pplus(a,scale(b,point(-Q)));}using Mask=__uint128_t;
long long symbolic_boxes=0,symbolic_cuts=0,symbolic_new=0;
struct Cover{
 const Geom& g;R U,K,B,H,A0,rt3r;I bound;vector<Pt> hp,qp;vector<Mask> inc[3];int n;
 Cover(const Geom& gg):g(gg){rt3r={rt3,rt3+1};U={g.ul,g.uu};K=point(g.k*Q);B=divi(point(g.m*Q),rt3r);H=point(g.H);A0=mul(rt3r,rat(g.m*g.m,4)); // A0=(U²+k²)/2
 vector<Pt> V{{B,point(0)},{mul(B,rat(1,2)),H},{neg(mul(B,rat(1,2))),H},{neg(B),point(0)},{neg(mul(B,rat(1,2))),neg(H)},{mul(B,rat(1,2)),neg(H)}};
 for(int i=0;i<6;i++)for(int j=0;j<4;j++)hp.push_back(pplus(scale(V[i],rat(4-j,4)),scale(V[(i+1)%6],rat(j,4))));hp.push_back({point(0),point(0)});for(auto p:V)hp.push_back(scale(p,rat(1,2)));
 for(int i=-4;i<=4;i++)for(int j=-4;j<=4;j++)qp.push_back({sub(mul(U,rat(i,8)),mul(K,rat(j,8))),add(mul(K,rat(i,8)),mul(U,rat(j,8)))});n=hp.size()+qp.size();assert(n==112);bound=B.h+g.Wd.h;
 int corners[]={31,39,103,111};for(int label=0;label<3;label++){
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){Pt d=pminus(V[i],V[j]);if(label==2)d.y=neg(d.y);if(ab(add(mul(U,d.x),mul(K,d.y))).l>2*A0.h||ab(sub(mul(U,d.y),mul(K,d.x))).l>2*A0.h)inc[label].push_back((Mask(1)<<(i*4))|(Mask(1)<<(j*4)));}
 for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){Pt d=pminus(qp[corners[i]-31],qp[corners[j]-31]);if(ab(d.y).l>2*H.h||add(ab(d.x),divi(ab(d.y),rt3r)).l>2*B.h||(i==0&&j==3)||(i==1&&j==2))inc[label].push_back((Mask(1)<<corners[i])|(Mask(1)<<corners[j]));}
 }
 }
 R fromH(Pt p,R v,int i)const{R Y=add(i==2?neg(p.y):p.y,v),ky=mul(K,Y),uy=mul(U,Y);R l=mx(divi(sub(neg(A0),ky),U),divi(add(neg(A0),uy),K)),h=mn(divi(sub(A0,ky),U),divi(add(A0,uy),K));return{sub(l,p.x).l,sub(h,p.x).h};}
 R fromQ(Pt p,R v)const{R y=ab(sub(p.y,v));if(y.l>H.h)return{1,0};I w=sub(B,divi(y,rt3r)).h;return{p.x.l-w,p.x.h+w};}
 bool alternating(Mask a,Mask b,vector<int> const& rim)const{int first=-1,last=-1,tr=0;for(int j:rim){int v=((a>>j)&1)?0:((b>>j)&1)?1:-1;if(v<0)continue;if(first<0)first=v;else if(v!=last)tr++;last=v;}return first>=0&&tr+(first!=last)>=4;}
 bool topo(Mask a,Mask b,Mask c,R ch)const{Mask z[3]={a&~(b|c),b&~(a|c),c&~(a|b)};if(ch.l>=0)for(int j:{4,5,6,7,8}){Mask v=Mask(1)<<j;z[0]|=v;z[1]&=~v;z[2]&=~v;}if(ch.h<=-Q/2)for(int j:{16,17,18,19,20}){Mask v=Mask(1)<<j;z[1]|=v;z[0]&=~v;z[2]&=~v;}
 vector<int> hr,qr;for(int j=0;j<24;j++)hr.push_back(j);for(int j=0;j<9;j++)qr.push_back(31+j);for(int j=1;j<9;j++)qr.push_back(31+j*9+8);for(int j=7;j>=0;j--)qr.push_back(31+72+j);for(int j=7;j>0;j--)qr.push_back(31+9*j);
 for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)if(alternating(z[i],z[j],hr)||alternating(z[i],z[j],qr))return true;return false;}
 // Whole-slice image/preimage inclusion, with outward endpoint and shift intervals.
 void constrain_slice(R y,bool target,int owner,R c,R C,R (&dom)[3])const{
  R v[3]={sub(c,C),add(sub(c,C),point(Q)),sub(neg(c),C)};
  if(!target){R w=sub(B,divi(ab(y),rt3r));if(w.l<=0)return;
    dom[owner]=clip(dom[owner],fromH(Pt{neg(w),y},v[owner],owner));
    dom[owner]=clip(dom[owner],fromH(Pt{w,y},v[owner],owner));
  }else{R ky=mul(K,y),uy=mul(U,y);
    R l=mx(divi(sub(neg(A0),ky),U),divi(add(neg(A0),uy),K));
    R h=mn(divi(sub(A0,ky),U),divi(add(A0,uy),K));
    if(h.l<=l.h)return; // enforce only guaranteed positive target slice, not zero-capacity corner
    dom[owner]=clip(dom[owner],fromQ(Pt{l,y},v[owner]));
    dom[owner]=clip(dom[owner],fromQ(Pt{h,y},v[owner]));
  }
 }
 void cuts(R c,R C,vector<pair<Mask,Mask>> (&split)[3],R (&dom)[3])const{
 R v[3]={sub(c,C),add(sub(c,C),point(Q)),sub(neg(c),C)};
 for(int target=0;target<2;target++){R elig[3];I Hsafe=target?g.Wd.l:g.H;I Hout=target?g.H:g.Wd.h;
 for(int i=0;i<3;i++){R off=target?v[i]:(i==2?v[i]:neg(v[i])); // source h center = -c-C = v[2]
 elig[i]={off.l-Hout,off.h+Hout};}
 vector<I> marks{-Hsafe,Hsafe};for(auto r:elig){if(r.l>-Hsafe&&r.l<Hsafe)marks.push_back(r.l);if(r.h>-Hsafe&&r.h<Hsafe)marks.push_back(r.h);}sort(marks.begin(),marks.end());marks.erase(unique(marks.begin(),marks.end()),marks.end());
 for(size_t j=0;j+1<marks.size();j++){I y=(marks[j]+marks[j+1])/2;if(y==marks[j]||y==marks[j+1])continue;int owner=-1,count=0;for(int i=0;i<3;i++)if(elig[i].l<=y&&y<=elig[i].h){owner=i;count++;}if(count!=1)continue;constrain_slice(point(y),target,owner,c,C,dom);Mask below=0,above=0;auto& pts=target?qp:hp;int start=target?31:0;for(size_t a=0;a<pts.size();a++){if(pts[a].y.h<y)below|=Mask(1)<<(a+start);if(pts[a].y.l>y)above|=Mask(1)<<(a+start);}if(!below||!above)continue;for(int i=0;i<3;i++)if(i!=owner)split[i].push_back({below,above});}
 }
 }

 // Exact affine expressions for four times a height: a+u*U+x*c+y*C.
 struct Lin{I a=0,u=0,x=0,y=0;bool operator==(Lin const&o)const{return a==o.a&&u==o.u&&x==o.x&&y==o.y;}};
 Lin ladd(Lin a,Lin b)const{return{a.a+b.a,a.u+b.u,a.x+b.x,a.y+b.y};}Lin lneg(Lin a)const{return{-a.a,-a.u,-a.x,-a.y};}
 R leval(Lin f,R c,R C)const{W l=(W)f.a*Q,h=l;for(auto [z,r]:{make_pair(f.u,U),make_pair(f.x,c),make_pair(f.y,C)}){l+=(W)z*(z>=0?r.l:r.h);h+=(W)z*(z>=0?r.h:r.l);}return{fl(l,4),ce(h,4)};}
 // Widths multiplied by 8*k*m*U: polynomial coefficients in 1,U,U², times 1,c,C.
 struct Ex{array<I,9> v{};bool operator==(Ex const&o)const{return v==o.v;}};
 Ex exadd(Ex a,Ex b,int sign=1)const{for(int i=0;i<9;i++)a.v[i]+=sign*b.v[i];return a;}
 Ex fromlin(Lin r,I coeff,int power)const{Ex e;e.v[power]=coeff*r.a;e.v[power+1]=coeff*r.u;e.v[3+power]=coeff*r.x;e.v[6+power]=coeff*r.y;return e;}
 optional<Ex> symwidth(Lin z,R c,R C,bool hex,int dir)const{R r=leval(z,c,C);Lin f=z;if(hex){I H0=g.H;Lin top{2*g.m,0,0,0},bot=lneg(top);
  if(r.l>H0||r.h< -H0||(z==top&&dir>0)||(z==bot&&dir<0))return Ex{};
  if(r.l< -H0||r.h>H0||(r.l==-H0&&dir<0)||(r.h==H0&&dir>0))return nullopt;
  if(r.l>=0)f=z;else if(r.h<=0)f=lneg(z);else return nullopt;
  Ex e=fromlin(f,-4LL*g.k*g.m/g.m,1);e.v[1]+=16LL*g.k*g.m;return e;
 }else{Lin w{2*g.k,2,0,0},pl=(g.uu<g.k*Q?Lin{0,4,0,0}:Lin{4*g.k,0,0,0});R ar=ab(r),pr=leval(pl,c,C);if(ar.l>=g.Wd.h)return Ex{};
  if(g.Wd.l-ar.h>=pr.h)return fromlin(pl,3LL*g.m*g.m,0);
  if(r.l>=0)f=ladd(w,lneg(z));else if(r.h<=0)f=ladd(w,z);else return nullopt;
  if(f==Lin{})return Ex{};if(f==pl)return fromlin(pl,3LL*g.m*g.m,0);R fr=leval(f,c,C);if(fr.l<0||fr.h>pr.l)return nullopt;return fromlin(f,3LL*g.m*g.m,0);
 }}
 void symcuts(R c,R C,vector<pair<Mask,Mask>> (&split)[3],R (&dom)[3])const{
  Lin cs{0,0,4,0},ct{0,0,0,4},W4{2*g.k,2,0,0};
  vector<Lin> ts{{0,0,0,0},{1,0,0,0},{2,0,0,0},ladd(cs,{2*g.m,0,0,0}),cs,ladd(ct,W4),ladd(ct,lneg(W4))};
  long long before=symbolic_cuts;
  auto addcut=[&](Lin y,bool target){R r=leval(ladd(y,lneg(target?ct:cs)),c,C);constrain_slice(r,target,1,c,C,dom);Mask lo=0,hi=0;auto& pts=target?qp:hp;int start=target?31:0;for(size_t a=0;a<pts.size();a++){if(pts[a].y.h<r.l)lo|=Mask(1)<<(a+start);if(pts[a].y.l>r.h)hi|=Mask(1)<<(a+start);}if(lo&&hi){symbolic_cuts++;if(find(split[0].begin(),split[0].end(),make_pair(lo,hi))==split[0].end())symbolic_new++;split[0].push_back({lo,hi});split[2].push_back({lo,hi});}};
  for(auto t:ts)for(int dir:{-1,1}){R T=leval(t,c,C);int L=ce((W)ab(T).h+max(ab(c).h+g.H,ab(C).h+g.Wd.h),Q)+2;vector<array<optional<Ex>,4>> rows;vector<Lin> ys;
   for(int n=-L;n<=L;n++){Lin y=ladd(t,{4LL*n,0,0,0});ys.push_back(y);rows.push_back({symwidth(ladd(y,lneg(cs)),c,C,true,dir),symwidth(ladd(y,cs),c,C,true,dir),symwidth(ladd(y,lneg(ct)),c,C,false,dir),symwidth(ladd(y,ct),c,C,false,dir)});}
   auto diff=[&](auto &r)->optional<Ex>{for(auto &x:r)if(!x)return nullopt;return exadd(exadd(*r[0],*r[1]),exadd(*r[2],*r[3]),-1);};vector<optional<Ex>> pre(rows.size()),suf(rows.size());optional<Ex> z=Ex{};
   for(size_t i=0;i<rows.size();i++){auto d=diff(rows[i]);if(z&&d)z=exadd(*z,*d);else z=nullopt;pre[i]=z;}
   z=Ex{};for(int i=(int)rows.size()-1;i>=0;i--){auto d=diff(rows[i]);if(z&&d)z=exadd(*z,*d,-1);else z=nullopt;suf[i]=z;}
   for(size_t i=0;i+1<rows.size();i++){auto f=pre[i]?pre[i]:suf[i+1];if(!f)continue;Ex nf=exadd(Ex{},*f,-1);auto test=[&](optional<Ex> a,Ex b,Lin y,bool target){if(a&&*a==b&&!(*a==Ex{}))addcut(y,target);};test(rows[i][0],*f,ys[i],false);test(rows[i+1][2],*f,ys[i+1],true);test(rows[i+1][1],nf,lneg(ys[i+1]),false);test(rows[i][3],nf,lneg(ys[i]),true);}
  }
  if(symbolic_cuts>before)symbolic_boxes++;for(auto& s:split){sort(s.begin(),s.end());s.erase(unique(s.begin(),s.end()),s.end());}
 }
 bool fails(R c,R C,R (&out)[3],const R* input=nullptr)const{vector<pair<Mask,Mask>> splitcuts[3];R dom[3]={{-bound,bound},{-bound,bound},{-bound,bound}};cuts(c,C,splitcuts,dom);symcuts(c,C,splitcuts,dom);R v[3]={sub(c,C),add(sub(c,C),point(Q)),sub(neg(c),C)};struct MR{Mask m;R r;};vector<MR> masks[3];Mask all=(Mask(1)<<n)-1;for(int i=0;i<3;i++){vector<R> I;R domain=dom[i];if(input)domain=clip(domain,input[i]);for(Pt p:hp)I.push_back(fromH(p,v[i],i));for(Pt p:qp)I.push_back(fromQ(p,v[i]));Mask must=0;
  if(i==0&&c.l>=0){for(int j:{4,5,6,7,8}){domain=clip(domain,I[j]);must|=Mask(1)<<j;}}
  if(i==1&&c.h<=-Q/2){for(int j:{16,17,18,19,20}){domain=clip(domain,I[j]);must|=Mask(1)<<j;}}
  if(domain.l>domain.h)return true;vector<int64_t> ep{domain.l,domain.h};for(auto& a:I){a=clip(a,domain);if(a.l<=a.h){ep.push_back(a.l);ep.push_back(a.h);}}
  sort(ep.begin(),ep.end());ep.erase(unique(ep.begin(),ep.end()),ep.end());
  vector<R> cells;for(size_t j=0;j<ep.size();j++){cells.push_back(point(ep[j]));if(j+1<ep.size()&&ep[j]<ep[j+1])cells.push_back({ep[j],ep[j+1]});}
  for(auto cell:cells){Mask mask=0;for(int j=0;j<n;j++)if(I[j].l<=cell.l&&cell.h<=I[j].h)mask|=Mask(1)<<j;vector<Mask> st{mask};while(!st.empty()){Mask m=st.back();st.pop_back();if((m&must)!=must)continue;bool split=false;for(auto [aa,bb]:splitcuts[i])if((m&aa)&&(m&bb)){st.push_back(m&~aa);st.push_back(m&~bb);split=true;break;}if(split)continue;for(Mask p:inc[i])if((m&p)==p){Mask a=p&(-p);st.push_back(m^a);st.push_back(m^(p^a));split=true;break;}if(split)continue;bool sub=false;for(auto &a:masks[i])if((m|a.m)==a.m){a.r.l=min(a.r.l,cell.l);a.r.h=max(a.r.h,cell.h);sub=true;break;}if(sub)continue;auto& ms=masks[i];R range=cell;ms.erase(remove_if(ms.begin(),ms.end(),[&](MR a){if((m|a.m)==m){range.l=min(range.l,a.r.l);range.h=max(range.h,a.r.h);return true;}return false;}),ms.end());ms.push_back({m,range});}}
 }
 bool feasible=false;for(int i=0;i<3;i++)out[i]={INT64_MAX,INT64_MIN};
 for(auto a:masks[0])for(auto b:masks[1])for(auto d:masks[2])if((a.m|b.m|d.m)==all&&!topo(a.m,b.m,d.m,c)){feasible=true;MR v[3]={a,b,d};for(int i=0;i<3;i++){out[i].l=min(out[i].l,v[i].r.l);out[i].h=max(out[i].h,v[i].r.h);}}
 return !feasible;}
};
#ifndef ROUND10_LIBRARY
int main(int argc,char**argv){assert(argc>=2);int res=argc>2?atoi(argv[2]):64;ifstream f(argv[1]);string l;getline(f,l);cout<<"m,k,sh,ss,c_lo,c_hi,e_lo,e_hi,r0_lo,r0_hi,r1_lo,r1_hi,r2_lo,r2_hi\n";long long count=0,boxes=0,surv=0;set<pair<int,int>> kept;while(getline(f,l)){replace(l.begin(),l.end(),',',' ');istringstream is(l);int m,k,sh,ss;Box b;is>>m>>k>>sh>>ss>>b.c.l>>b.c.h>>b.e.l>>b.e.h;count++;Geom g(m,k);Cover cover(g);vector<Box> st{b};while(!st.empty()){b=st.back();st.pop_back();boxes++;R q=clip(add(add(b.c,sub(point(g.H),g.Wd)),b.e),{0,g.H+g.Wd.h});if(q.l>q.h||b.c.l+q.l>g.H+g.Wd.h)continue;R c=sh==1?b.c:neg(b.c),C=ss==1?q:neg(q);if(g.edge(c,C))continue;bool fail=false;for(int w:{3,0,2,1,4,5,6}){for(int sg:{-1,1})if(g.flux(c,C,w,sg)){fail=true;break;}if(fail)break;}R shifts[3];if(fail||cover.fails(c,C,shifts))continue;I cw=b.c.h-b.c.l,ew=b.e.h-b.e.l;if(max(cw,ew)<=Q/res){cout<<m<<','<<k<<','<<sh<<','<<ss<<','<<b.c.l<<','<<b.c.h<<','<<b.e.l<<','<<b.e.h;for(auto r:shifts)cout<<','<<r.l<<','<<r.h;cout<<'\n';surv++;kept.emplace(m,k);continue;}Box bb=b;R *r=cw>=ew?&b.c:&b.e,*s=cw>=ew?&bb.c:&bb.e;I mid=(r->l+r->h)/2;r->h=mid;s->l=mid;st.push_back(b);st.push_back(bb);}
 if(count%2000==0)cerr<<"count="<<count<<" boxes="<<boxes<<" survivors="<<surv<<" geoms="<<kept.size()<<"\n";
 }cerr<<"TOTAL input="<<count<<" boxes="<<boxes<<" survivors="<<surv<<" geoms="<<kept.size()<<"\n";for(auto [m,k]:kept)cerr<<m<<','<<k<<' ';cerr<<'\n';cerr<<"symbolic_boxes="<<symbolic_boxes<<" symbolic_cut_events="<<symbolic_cuts<<" new_mask_cuts="<<symbolic_new<<"\n";}

#endif
