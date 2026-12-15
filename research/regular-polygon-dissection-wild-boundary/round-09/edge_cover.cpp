#define main level_main
#include "level_all.cpp"
#undef main
R mul(R a,R b){W v[4]={(W)a.l*b.l,(W)a.l*b.h,(W)a.h*b.l,(W)a.h*b.h};return {fl(*min_element(v,v+4),Q),ce(*max_element(v,v+4),Q)};}R divi(R a,R b){assert(b.l>0);return {min({fl((W)a.l*Q,b.l),fl((W)a.l*Q,b.h),fl((W)a.h*Q,b.l),fl((W)a.h*Q,b.h)}),max({ce((W)a.l*Q,b.l),ce((W)a.l*Q,b.h),ce((W)a.h*Q,b.l),ce((W)a.h*Q,b.h)})};}R rat(I a,I b){return{fl((W)a*Q,b),ce((W)a*Q,b)};}R mn(R a,R b){return{min(a.l,b.l),min(a.h,b.h)};}R mx(R a,R b){return{max(a.l,b.l),max(a.h,b.h)};}
struct Pt{R x,y;};Pt pplus(Pt a,Pt b){return{add(a.x,b.x),add(a.y,b.y)};}Pt scale(Pt a,R b){return{mul(a.x,b),mul(a.y,b)};}Pt pminus(Pt a,Pt b){return pplus(a,scale(b,point(-Q)));}using Mask=__uint128_t;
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
 bool fails(R c,R C)const{R v[3]={sub(c,C),add(sub(c,C),point(Q)),sub(neg(c),C)};vector<Mask> masks[3];Mask all=(Mask(1)<<n)-1;for(int i=0;i<3;i++){vector<R> I;R domain{-bound,bound};for(Pt p:hp)I.push_back(fromH(p,v[i],i));for(Pt p:qp)I.push_back(fromQ(p,v[i]));Mask must=0;
  if(i==0&&c.l>=0){for(int j:{4,5,6,7,8}){domain=clip(domain,I[j]);must|=Mask(1)<<j;}}
  if(i==1&&c.h<=-Q/2){for(int j:{16,17,18,19,20}){domain=clip(domain,I[j]);must|=Mask(1)<<j;}}
  if(domain.l>domain.h)return true;vector<int64_t> ep{domain.l,domain.h};for(auto& a:I){a=clip(a,domain);if(a.l<=a.h){ep.push_back(a.l);ep.push_back(a.h);}}
  sort(ep.begin(),ep.end());ep.erase(unique(ep.begin(),ep.end()),ep.end());
  for(auto x:ep){Mask mask=0;for(int j=0;j<n;j++)if(I[j].l<=x&&x<=I[j].h)mask|=Mask(1)<<j;vector<Mask> st{mask};while(!st.empty()){Mask m=st.back();st.pop_back();if((m&must)!=must)continue;bool split=false;for(Mask p:inc[i])if((m&p)==p){Mask a=p&(-p);st.push_back(m^a);st.push_back(m^(p^a));split=true;break;}if(split)continue;bool sub=false;for(Mask a:masks[i])if((m|a)==a){sub=true;break;}if(sub)continue;auto& ms=masks[i];ms.erase(remove_if(ms.begin(),ms.end(),[&](Mask a){return(m|a)==m;}),ms.end());ms.push_back(m);}}
 }
 for(Mask a:masks[0])for(Mask b:masks[1])for(Mask c:masks[2])if((a|b|c)==all)return false;return true;}
};
int main(int argc,char**argv){assert(argc>=2);int res=argc>2?atoi(argv[2]):64;ifstream f(argv[1]);string l;getline(f,l);cout<<"m,k,sh,ss,c_lo,c_hi,e_lo,e_hi\n";long long count=0,boxes=0,surv=0;set<pair<int,int>> kept;while(getline(f,l)){replace(l.begin(),l.end(),',',' ');istringstream is(l);int m,k,sh,ss;Box b;is>>m>>k>>sh>>ss>>b.c.l>>b.c.h>>b.e.l>>b.e.h;count++;Geom g(m,k);Cover cover(g);vector<Box> st{b};while(!st.empty()){b=st.back();st.pop_back();boxes++;R q=clip(add(add(b.c,sub(point(g.H),g.Wd)),b.e),{0,g.H+g.Wd.h});if(q.l>q.h||b.c.l+q.l>g.H+g.Wd.h)continue;R c=sh==1?b.c:neg(b.c),C=ss==1?q:neg(q);if(g.edge(c,C))continue;bool fail=false;for(int w:{3,0,2,1,4,5,6}){for(int sg:{-1,1})if(g.flux(c,C,w,sg)){fail=true;break;}if(fail)break;}if(fail||cover.fails(c,C))continue;I cw=b.c.h-b.c.l,ew=b.e.h-b.e.l;if(max(cw,ew)<=Q/res){cout<<m<<','<<k<<','<<sh<<','<<ss<<','<<b.c.l<<','<<b.c.h<<','<<b.e.l<<','<<b.e.h<<'\n';surv++;kept.emplace(m,k);continue;}Box bb=b;R *r=cw>=ew?&b.c:&b.e,*s=cw>=ew?&bb.c:&bb.e;I mid=(r->l+r->h)/2;r->h=mid;s->l=mid;st.push_back(b);st.push_back(bb);}
 if(count%2000==0)cerr<<"count="<<count<<" boxes="<<boxes<<" survivors="<<surv<<" geoms="<<kept.size()<<"\n";
 }cerr<<"TOTAL input="<<count<<" boxes="<<boxes<<" survivors="<<surv<<" geoms="<<kept.size()<<"\n";for(auto [m,k]:kept)cerr<<m<<','<<k<<' ';cerr<<'\n';}
