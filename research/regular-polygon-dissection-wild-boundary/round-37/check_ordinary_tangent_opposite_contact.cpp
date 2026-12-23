// Closed C-foreign charts only. The nonforeign equality endpoint has a separate proof.
// A stationary triangle-tip material, tangent on the square rim, also
// the unique source remote. The test never assumes fractional supports are connected.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;using I=long long;constexpr I D=1000000, H=1316074, R=759836, SQ=1732051;
struct P{I x,y;P operator+(P b)const{return{x+b.x,y+b.y};}P operator-(P b)const{return{x-b.x,y-b.y};}P operator-()const{return{-x,-y};}I dot(P b)const{return (x*b.x+y*b.y)/D;}};
P S[3]={{0,0},{1519671,0},{759836,H}}, Q[4]={{0,0},{D,0},{D,D},{0,D}};
// Strictly interior small subtriangles in the two compulsory open caps.
P cap[3][3]={ {},{{1000010,10},{1519640,10},{1000010,900040}},
 {{577400,1000010},{759835,1316040},{942290,1000010}} };
P norms[7]={{-D,0},{D,0},{0,-D},{0,D},{0,-D},{-866025,500000},{866025,500000}};
I bs[7]={0,D,0,D,0,0,H};
I sm(P p){return min({p.y,(SQ*p.x/D-p.y)/2,H-(SQ*p.x/D+p.y)/2});}
I qm(P p){return min({p.x,p.y,D-p.x,D-p.y});}

struct Rg{I l,h;I mid()const{return(l+h)/2;}I w()const{return(h-l+1)/2;}};
struct Box{Rg v[7];};
I Aoff=0,Aerr=0;P back0(P q){return{q.x-Aoff,q.y};}P for0(P p){return{p.x+Aoff,p.y};}
I cm(int i,P p){return min(sm(p),(i==1?p.x+Aoff:p.y)-D);}
struct M{int i,quad,det;I c,s,eta,e;P Y;
 P u(P p)const{return{(c*p.x-s*det*p.y)/D,(s*p.x+c*det*p.y)/D};}
 P b(P q)const{return{(c*q.x+s*q.y)/D,det*(-s*q.x+c*q.y)/D};}
 P f(P p)const{return Y+u(p-S[i]);}P g(P q)const{return S[i]+b(q-Y);}
 void init(const Rg*r){I t=r[0].mid(),den=D*D+t*t;
   c=(D*D-t*t)*D/den;s=2*D*t*D/den;
   for(int k=0;k<quad;k++){I x=c;c=-s;s=x;}
   eta=2*r[0].w()+8; Y={r[1].mid(),r[2].mid()};e=r[1].w()+r[2].w()+2*eta+60;
 }
} m[3];
int cas,mask[3];long long nnode=0,nbox=0,nfirst=0,nreturn=0,nseam=0,dead=0;int maxdep=0;
bool row(Rg*r,P n,I b){I z=b*D;
 for(int a=0;a<2;a++){I k=a?n.y:n.x,j=a?n.x:n.y;Rg &u=r[1+a],&v=r[2-a];
  I rem=z-j*(j>=0?v.l:v.h);
  if(k>0)u.h=min(u.h,rem/k+2);else if(k<0)u.l=max(u.l,rem/k-2);else if(rem<0)return false;
  if(u.l>u.h)return false;
 }return true;
}
bool narrow(Box&B){
 Aoff=B.v[6].mid();Aerr=B.v[6].w();
 for(int i=1;i<=2;i++){Rg*r=B.v+3*(i-1);m[i].init(r);const M&a=m[i];I eps=2*a.eta+100;
 for(int rep=0;rep<3;rep++){
  for(P x:cap[i]){P v=a.u(x-S[i]);
   r[1].l=max(r[1].l,-v.x-eps);r[1].h=min(r[1].h,D-v.x+eps);
   r[2].l=max(r[2].l,-v.y-eps);r[2].h=min(r[2].h,D-v.y+eps);}
  if(r[1].l>r[1].h||r[2].l>r[2].h)return false;
  for(int k=0;k<4;k++)if((mask[i]>>k)&1)for(int j=0;j<7;j++){
    P nn=a.u(norms[j]);I b=bs[j]-norms[j].dot(S[i])-nn.dot(Q[k])+eps;
    if(j<4)b+=Aerr -norms[j].dot({Aoff,0});
    if(!row(r,-nn,b))return false;
  }
 }m[i].init(r);}
 return true;
}
struct Spot{P p;I e;};vector<P> prob[3][3];
void initpoints(){for(int i=1;i<=2;i++)for(int level=0;level<3;level++){
 int n=level==0?3:level==1?7:13;
 for(int a=0;a<=n;a++)for(int b=0;b<=n-a;b++){int c=n-a-b;
   prob[i][level].push_back({(a*cap[i][0].x+b*cap[i][1].x+c*cap[i][2].x)/n,
                            (a*cap[i][0].y+b*cap[i][1].y+c*cap[i][2].y)/n});}
}}
bool in0(P z,I e){
 z=back0(z);e+=Aerr;
 if(sm(z)<=e+70)return false;
 if(abs(z.x)+abs(z.y)+2*e+80<100000)return true;
 return qm(m[1].f(z))<-(e+m[1].e+150)&&qm(m[2].f(z))<-(e+m[2].e+150);
}
bool coversTarget(P z){
 return sm(back0(z))>=-(Aerr+70)||sm(m[1].g(z))>=-(m[1].e+120)||sm(m[2].g(z))>=-(m[2].e+120);
}
bool insideFirst(int l,P z,I e){P p=m[l].g(z);return cm(l,p)>e+m[l].e+Aerr+130;}
struct Extra{int l;vector<Spot> q;};
// All these q are points in the same actual connected re-entry packet.
bool follow(int root,vector<Spot> in,int depth,int level){
 if(in.empty()||depth==0)return true;
 for(int l=1;l<=2;l++){
   bool ok=true;vector<Spot> after;
   for(const Spot& a:in){
     P y=m[l].f(a.p);I e=a.e+m[l].e+100;
     if(qm(y)<-e-80||in0(y,e)||insideFirst(1,y,e)||insideFirst(2,y,e)){ok=false;break;}
     if(depth>1&&sm(back0(y))>e+Aerr+80)after.push_back({back0(y),e+Aerr});
   }
   if(ok&&follow(root,after,depth-1,level))return true;
 }
 return false;
}
int prove(I W){
 int level=W>D/15?0:W>D/30?1:2;
 // In particular these points are in the compulsory target outside corner caps.
 const int n=level==2?48:16;
 for(int k=0;k<=n;k++){I u=(I)k*D/n;
  if(!coversTarget({D,u})||!coversTarget({u,D})||!coversTarget({0,u}))return 3;
 }
 if(level>=1)for(int k=1;k<12;k++)for(int j=1;j<12;j++){
  P z{(I)k*D/12,(I)j*D/12};if(!coversTarget(z))return 3;
 }
 for(int i=1;i<=2;i++){vector<Spot> next;
   for(P x:prob[i][level]){P y=m[i].f(x);I e=m[i].e+65;
    if(qm(y)<-e-80||in0(y,e)||insideFirst(3-i,y,e))return 1;
    if(sm(back0(y))>e+Aerr+80)next.push_back({back0(y),e+Aerr});
   }
   if(!follow(i,next,W>D/18?1:W>D/34?2:3,level))return 2;
 }
 // At all three physical corners foreign to a nonstationary owner, its
 // preimage is an actual stationary point. It cannot lie strictly inside a
 // forced nonstationary cap, nor in the interior of another first packet.
 for(int i=1;i<=2;i++)for(int k=0;k<4;k++)if((mask[i]>>k)&1){
   P z=m[i].g(Q[k]);I e=m[i].e+70;
   if(sm(z)<-e-70||qm(for0(z))<-e-Aerr-70)return 3;
   // A_i is stationary in BOTH tags, so z is outside all open first images.
   if(insideFirst(1,for0(z),e+Aerr)||insideFirst(2,for0(z),e+Aerr))return 3;
 }
 return 0;
}
void rec(Box B,int d){++nnode;maxdep=max(maxdep,d);if(!narrow(B)){++nbox;return;}
 I W=max(m[1].e,m[2].e)+Aerr;
 if(W<D/3){int z=prove(W);if(z==1){++nfirst;return;}if(z==2){++nreturn;return;}if(z==3){++nseam;return;}}
 int at=0;I best=-1;for(int k=0;k<7;k++){I w=B.v[k].w()*(k==0||k==3?3:1);if(w>best){best=w;at=k;}}
 if(d>=83||best<=4){++dead;printf("UNCLOSED %d %lld %lld %lld %lld %lld %lld %lld\n",d,B.v[0].mid(),B.v[1].mid(),B.v[2].mid(),B.v[3].mid(),B.v[4].mid(),B.v[5].mid(),Aoff);fflush(stdout);exit(1);}
 Rg old=B.v[at];B.v[at].h=old.mid();rec(B,d+1);B.v[at]={old.mid(),old.h};rec(B,d+1);
}
int main(int argc,char**argv){if(argc!=4)return 2;cas=atoi(argv[1]);int a=atoi(argv[2]),b=atoi(argv[3]);
 if(cas<0||cas>=4||a<0||a>=8||b<0||b>=8)return 2;
 int ai=(cas&1)?2:1,ci=3-ai,di=(cas&2)?ci:ai;mask[ai]|=1;mask[ci]|=4;mask[di]|=8;
 m[1].i=1;m[2].i=2;m[1].quad=a%4;m[2].quad=b%4;m[1].det=a<4?1:-1;m[2].det=b<4?1:-1;
 initpoints();Box B;for(auto&r:B.v)r={0,D};B.v[6]={0,57680};rec(B,0);
 printf("%d %d %d %lld %lld %lld %lld %lld %lld %d\n",cas,a,b,nnode,nbox,nfirst,nreturn,nseam,dead,maxdep);
 return 0;}
