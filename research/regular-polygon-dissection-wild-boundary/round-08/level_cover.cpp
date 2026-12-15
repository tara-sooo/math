// Interval certificate for all phases tested of the centrally-symmetric vertical Hall network.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>
using namespace std; using I=int64_t;using W=__int128_t;
constexpr I Q=1LL<<24;
I flo(W n,W d){assert(d>0);return n>=0?n/d:-((-n+d-1)/d);}I cei(W n,W d){return -flo(-n,d);}
I root(W n){assert(n>=0);I a=sqrt((long double)n);while((W)(a+1)*(a+1)<=n)++a;while((W)a*a>n)--a;return a;}
struct R{I l,h;}; R val(I n){return {n*Q,n*Q};} R ratio(I n,I d){return {flo((W)n*Q,d),cei((W)n*Q,d)};}R add(R a,R b){return {a.l+b.l,a.h+b.h};}R neg(R a){return {-a.h,-a.l};}R sub(R a,R b){return add(a,neg(b));}R mul(R a,R b){W v[4]={(W)a.l*b.l,(W)a.l*b.h,(W)a.h*b.l,(W)a.h*b.h};return {flo(*min_element(v,v+4),Q),cei(*max_element(v,v+4),Q)};}R divi(R a,R b){assert(b.l>0);return {min({flo((W)a.l*Q,b.l),flo((W)a.l*Q,b.h),flo((W)a.h*Q,b.l),flo((W)a.h*Q,b.h)}),max({cei((W)a.l*Q,b.l),cei((W)a.l*Q,b.h),cei((W)a.h*Q,b.l),cei((W)a.h*Q,b.h)})};}R ab(R a){return {max({a.l,-a.h,(I)0}),max(a.h,-a.l)};}R mn(R a,R b){return {min(a.l,b.l),min(a.h,b.h)};}R mx(R a,R b){return {max(a.l,b.l),max(a.h,b.h)};}R cap(R a,R b){return {max(a.l,b.l),min(a.h,b.h)};}R sqrtr(R a){assert(a.l>=0);return {root((W)a.l*Q),root((W)a.h*Q)+1};}R half(R a){return {flo(a.l,2),cei(a.h,2)};}
struct Geometry{
 int fam,J,Y,k; I P,den; R x,u,v,D,A,K,U,H,coef,flat,midslope,topslope; bool horizontal;
 Geometry(int f,I p,I q,int j,int y,int kk):fam(f),J(j),Y(y),k(kk),P(p),den(q){
  R rt={root(3*(W)Q*Q),root(3*(W)Q*Q)+1};D=mul(rt,ratio(q,2*p));A=mul(D,val(3));K=val(k);U=sqrtr(sub(A,mul(K,K)));H=half(add(K,U));coef=divi(A,mul(K,U));
  horizontal=f==1;
  if(f==0){x=ratio(j,y);u=v=half(x);}else if(f==1){x=u=ratio(j,4);v=val(0);}else{x=ratio(j,3);u=ratio(j+3*y,6);v=ratio(j-3*y,6);}
  flat=divi(mul(val(2),D),x);midslope=divi(D,mul(x,u));if(!horizontal)topslope=divi(D,mul(u,v));
 }
 // Conservative range of horizontal widths for nonnegative distance from the centre.
 R hex(R r)const{ I lo=INT64_MAX,hi=0; auto use=[&](R w){lo=min(lo,max((I)0,w.l));hi=max(hi,max((I)0,w.h));};
  if(!horizontal&&r.l<=v.h)use(flat);
  if(r.h>=v.l&&r.l<=u.h){R a=cap(r,{v.l,u.h});use(mul(midslope,sub(add(x,u),a)));}
  if(!horizontal&&r.h>=u.l&&r.l<=x.h){R a=cap(r,{u.l,x.h});use(mul(topslope,sub(x,a)));}
  if(r.h>=x.l)use(val(0));
  assert(lo!=INT64_MAX);return {lo,hi};
 }
 R square(R r)const{return mul(coef,mn(mn(K,U),mx(val(0),sub(H,r))));}
 // Box (c>=0,e), cQ_abs=c+x-H+e; e is support maximum difference.
 bool centers(R c,R e,int sh,int ss,R &ch,R &cs)const{
   R q=cap(add(sub(add(c,x),H),e),{0,add(x,H).h});if(q.l>q.h)return false;
   if(add(c,q).l>add(x,H).h)return false;
   ch=sh==1?c:neg(c);cs=ss==1?q:neg(q);
   // source hex and target square, actual id, upward translation, reflection
   if(ab(sub(add(ch,val(1)),cs)).l>add(x,H).h)return false;
   R Smin=sub(ch,x),Smax=add(ch,x),Tmin=sub(cs,H),Tmax=add(cs,H);
   if(Tmax.l>mx(add(Smax,val(1)),neg(Smin)).h||Tmin.h<mn(Smin,neg(Smax)).l)return false;
   if(Smax.l>mx(Tmax,neg(Tmin)).h||Smin.h<mn(sub(Tmin,val(1)),neg(Tmax)).l)return false;
   return true;
 }
 struct Row{R p,m,q,n;};
 bool fails(R ch,R cs,I t)const{
  int L=cei((W)max({ab(ch).h+x.h,ab(cs).h+H.h})+2*Q,Q);vector<Row> rows;rows.reserve(2*L+1);
  I totlo=0,tothi=0;for(int j=-L;j<=L;j++){R y={j*Q+t,j*Q+t};Row z{hex(ab(sub(y,ch))),hex(ab(sub(neg(y),ch))),square(ab(sub(y,cs))),square(ab(sub(neg(y),cs)))};rows.push_back(z);totlo+=z.p.l+z.m.l-z.q.h-z.n.h;tothi+=z.p.h+z.m.h-z.q.l-z.n.l;}
  if(totlo>0||tothi<0)return true;
  I prelo=0,prehi=0,suflo=totlo,sufhi=tothi;for(size_t i=0;i+1<rows.size();i++){auto z=rows[i];auto zz=rows[i+1];I dl=z.p.l+z.m.l-z.q.h-z.n.h,dh=z.p.h+z.m.h-z.q.l-z.n.l;prelo+=dl;prehi+=dh;suflo-=dl;sufhi-=dh;I fl=max(prelo,-sufhi),fh=min(prehi,-suflo);if(fl>fh||fl>min(z.p.h,zz.q.h)||fh<-min(zz.m.h,z.n.h))return true;}
  return false;
 }
};

using Mask=__uint128_t;
struct Pt{R x,y;};Pt padd(Pt a,Pt b){return {add(a.x,b.x),add(a.y,b.y)};}Pt times(Pt a,R b){return {mul(a.x,b),mul(a.y,b)};}Pt opp(Pt a){return {neg(a.x),neg(a.y)};}
struct Cover{
 const Geometry &g; vector<Pt> hp,qp,hn; R C,W0; I bound;int n; vector<Mask> incompatible[3];
 Cover(const Geometry &G,int sign):g(G){
  R rt={root(3*(W)Q*Q),root(3*(W)Q*Q)+1};R X=g.x,Y=g.fam==0?val(0):g.fam==1?g.x:val(g.Y);if(sign<0)Y=neg(Y);
  Pt a{divi(mul(rt,Y),val(3)),X},b{mul(rt,add(divi(Y,val(6)),half(X))),half(sub(X,Y))},c{mul(rt,sub(half(X),divi(Y,val(6)))),neg(half(add(X,Y)))};
  // Reflecting x flips sign of theta and reverses vertex order; formula remains cyclic.
  vector<Pt> H{a,b,c,opp(a),opp(b),opp(c)};
  for(int i=0;i<3;i++)hn.push_back(padd(H[i],H[i+1]));
  for(int i=0;i<6;i++)for(int j=0;j<4;j++)hp.push_back(padd(times(H[i],ratio(4-j,4)),times(H[(i+1)%6],ratio(j,4))));
  hp.push_back({val(0),val(0)});for(auto p:H)hp.push_back(times(p,ratio(1,2)));
  for(int a=-4;a<=4;a++)for(int b=-4;b<=4;b++)qp.push_back({sub(mul(g.U,ratio(a,8)),mul(g.K,ratio(b,8))),add(mul(g.K,ratio(a,8)),mul(g.U,ratio(b,8)))});
  // 31 + 81 = 112 sample points. Opposite corner bits 31,39,103,111.
  n=hp.size()+qp.size();assert(n<128);C=ratio(3*g.den,2*g.P);W0=half(g.A);
  bound=add(g.H,divi(mul(val(2),rt),val(1))).h+20*Q; // arbitrary larger bound below replaced by exact horizontal support
  I hx=0;for(auto p:H)hx=max(hx,ab(p.x).h);bound=hx+g.H.h;
  vector<int> corners={(int)hp.size(),(int)hp.size()+8,(int)hp.size()+72,(int)hp.size()+80};
  for(int label=0;label<3;label++){
   // A common owner must contain both vertices in both placements. Width/difference-body tests.
   for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
    Pt v=padd(H[i],opp(H[j]));if(label==2)v.y=neg(v.y);
    if(ab(add(mul(g.U,v.x),mul(g.K,v.y))).l>g.A.h || ab(sub(mul(g.U,v.y),mul(g.K,v.x))).l>g.A.h)
     incompatible[label].push_back((Mask(1)<<(4*i))|(Mask(1)<<(4*j)));
   }
   for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){
    Pt v=padd(qp[corners[i]-hp.size()],opp(qp[corners[j]-hp.size()]));if(label==2)v.y=neg(v.y);bool bad=(i==0&&j==3)||(i==1&&j==2);
    for(Pt nn:hn)if(ab(add(mul(nn.x,v.x),mul(nn.y,v.y))).l>2*C.h)bad=true;
    if(bad)incompatible[label].push_back((Mask(1)<<corners[i])|(Mask(1)<<corners[j]));
   }
  }

 }
 R fromH(Pt p,R shift,int flip)const{R Y=add(flip?neg(p.y):p.y,shift);R kl=mul(g.K,Y),ul=mul(g.U,Y);
  R lo=mx(divi(sub(neg(W0),kl),g.U),divi(add(neg(W0),ul),g.K));R hi=mn(divi(sub(W0,kl),g.U),divi(add(W0,ul),g.K));return {sub(lo,p.x).l,sub(hi,p.x).h};}
 R fromQ(Pt p,R shift,int flip)const{R Y=sub(p.y,shift);if(flip)Y=neg(Y);R r{-bound,bound};for(Pt n:hn){if(n.x.h<0)n=opp(n);if(n.x.l<=0)continue;R v=mul(n.y,Y);R lo=add(p.x,divi(sub(v,C),n.x)),hi=add(p.x,divi(add(v,C),n.x));r=cap(r,{lo.l,hi.h});}return r;}
 bool fails(R ch,R cs)const{
  R v[3]={sub(ch,cs),add(sub(ch,cs),val(1)),sub(neg(ch),cs)};
  vector<Mask> masks[3];Mask all=(Mask(1)<<n)-1;
  for(int i=0;i<3;i++){vector<R> I;for(Pt p:hp)I.push_back(cap(fromH(p,v[i],i==2),{-bound,bound}));for(Pt p:qp)I.push_back(cap(fromQ(p,v[i],i==2),{-bound,bound}));vector<int64_t> ep{-bound,bound};for(R a:I)if(a.l<=a.h){ep.push_back(a.l);ep.push_back(a.h);}for(auto x:ep){Mask m=0;for(int j=0;j<n;j++)if(I[j].l<=x&&x<=I[j].h)m|=Mask(1)<<j;vector<Mask> st{m};while(!st.empty()){m=st.back();st.pop_back();bool split=false;for(Mask pair:incompatible[i])if((m&pair)==pair){Mask first=pair&(-pair),second=pair^first;st.push_back(m^first);st.push_back(m^second);split=true;break;}if(split)continue;bool subs=false;for(Mask a:masks[i])if((m|a)==a){subs=true;break;}if(subs)continue;auto& ms=masks[i];ms.erase(remove_if(ms.begin(),ms.end(),[&](Mask a){return (a|m)==m;}),ms.end());ms.push_back(m);}}}
  for(Mask a:masks[0])for(Mask b:masks[1]){Mask m=a|b;for(Mask c:masks[2])if((m|c)==all)return false;}return true;
 }
};
struct Box{R c,e;};
int main(int argc,char**argv){assert(argc>=2);int resolution=argc>2?atoi(argv[2]):256;long long total=0,allboxes=0,surv=0,geoms=0;ifstream f(argv[1]);string line;getline(f,line);cout<<"family,P,Q,J,Y,k,hex_phase_sign,hex_sign,square_sign,c_lo,c_hi,e_lo,e_hi\n";while(getline(f,line)){replace(line.begin(),line.end(),',',' ');istringstream is(line);int fam,J,Y,k;I P,den;is>>fam>>P>>den>>J>>Y>>k;Geometry g(fam,P,den,J,Y,k);total++;bool kept=false;long long boxes=0,leaves=0;
 for(int phase:{-1,1}){if(fam!=2&&phase==-1)continue;Cover cover(g,phase);for(int sh:{-1,1})for(int ss:{-1,1}){vector<Box> st{{{0,g.H.h+Q/2},{-Q,Q}}};while(!st.empty()){Box b=st.back();st.pop_back();boxes++;R ch,cs;if(!g.centers(b.c,b.e,sh,ss,ch,cs))continue;bool ex=false;for(I t:{(I)0,Q/2,Q/4,Q/8,3*Q/8})if(g.fails(ch,cs,t)){ex=true;break;}if(ex)continue; if(cover.fails(ch,cs))continue;I cw=b.c.h-b.c.l,ew=b.e.h-b.e.l;if(max(cw,ew)<=Q/resolution){cout<<fam<<','<<P<<','<<den<<','<<J<<','<<Y<<','<<k<<','<<phase<<','<<sh<<','<<ss<<','<<b.c.l<<','<<b.c.h<<','<<b.e.l<<','<<b.e.h<<'\n';kept=true;leaves++;continue;}Box b2=b;R *r=cw>=ew?&b.c:&b.e,*s=cw>=ew?&b2.c:&b2.e;I mid=(r->l+r->h)/2;r->h=mid;s->l=mid;st.push_back(b);st.push_back(b2);}}}
 allboxes+=boxes;surv+=leaves;geoms+=kept;cerr<<total<<" fam="<<fam<<" P/Q="<<P<<"/"<<den<<" k="<<k<<" boxes="<<boxes<<" leaves="<<leaves<<" geoms="<<geoms<<"\n";
 }cerr<<"TOTAL candidates="<<total<<" boxes="<<allboxes<<" survivor_boxes="<<surv<<" surviving_geoms="<<geoms<<"\n";
}
