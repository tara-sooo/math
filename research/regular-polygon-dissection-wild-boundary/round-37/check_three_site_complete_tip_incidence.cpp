// Exact three-site Hall cap certificate, triangle side 1, square side 3^(1/4)/2.
// Build using c++ -O3 -std=c++17 file.cpp -o check without -DNDEBUG.
// ./check pair m (m=0..7); ./check other m (m=0..31).
// Only depth<=3; a failed root demand requires at least one strictly absent immediate neighbor.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cmath>
#include <cstdlib>
#include <cstdio>
#include <vector>
#include <set>
using I=long long;
using W=__int128_t;
constexpr I D=1LL<<22; // length and tan-half-angle grid; constants enclosed exactly below
I zz,side;
struct P{I x,y;};
P operator+(P a,P b){return {a.x+b.x,a.y+b.y};}
P operator-(P a,P b){return {a.x-b.x,a.y-b.y};}
struct Box{std::array<I,5> l,r;};
I ab(I x){return x<0?-x:x;}
I nup(P p){ assert(ab(p.x)<32*D&&ab(p.y)<32*D);I n=p.x*p.x+p.y*p.y;
 I s=(I)std::sqrt((double)n);while(s*s<n)++s;while(s&&(s-1)*(s-1)>=n)--s; return s;}
I ceildiv(I a,I b){assert(a>=0&&b>0);return(a+b-1)/b;}
I near(W a,W b){assert(b>0);return a>=0?(I)((2*a+b)/(2*b)):-(I)((-2*a+b)/(2*b));}
I mul(I a,I b){return near((W)a*b,D);}
P scale(P p,I k){return {mul(p.x,k),mul(p.y,k)};}
P mat(P u,int d,P x){return {near((W)u.x*x.x-(W)d*u.y*x.y,D),near((W)u.y*x.x+(W)d*u.x*x.y,D)};}
P inv(P u,int d,P x){return {near((W)u.x*x.x+(W)u.y*x.y,D), d*near(-(W)u.y*x.x+(W)u.x*x.y,D)};}
P rot(I t){W dd=(W)D*D,tt=(W)t*t;return {near((dd-tt)*D,dd+tt),near((W)2*t*dd,dd+tt)};}
std::vector<P> ss,qq;P V[3];

namespace Pair {
P Q,c,hu,H,g,off;int ge,he;I rd,rb,rc,rq,dc; bool fail;int reason,model,md=42,dp=3;I count[8]{},nodes=0,op=0;int top=0;
I marginTri(P p){return std::min({2*D*p.y,2*zz*p.x-D*p.y,2*zz*(D-p.x)-D*p.y});}
int stri(P p,I e){I k=marginTri(p), slack=2*D*(e+2+ceildiv(ab(p.x)+D,D));return k>slack?1:k< -slack?-1:0;}
int sq(P p,I e){p=p-c;I len=nup(p);I k=side/2-std::max(ab(near((W)Q.x*p.x+(W)Q.y*p.y,D)),ab(near((W)Q.x*p.y-(W)Q.y*p.x,D)));
 I slack=e+rc+ceildiv(rq*len,D)+4;return k>slack?1:k< -slack?-1:0;}
P nxt(int t,int i,P x,I&e){
 if(i==0)return x;
 if(i==1){if(!t){e+=3+ceildiv(2*nup(x),D);return off+mat(g,ge,x);}x=x-off;e+=3+ceildiv(2*nup(x),D);return inv(g,ge,x);}
 if(!t){x=x-H;e+=rd+3+ceildiv(rb*nup(x),D);return P{dc,0}+mat(hu,he,x);}x=x-P{dc,0};e+=rd+3+ceildiv(rb*nup(x),D);return H+inv(hu,he,x);
}
int pt(int t,int prev,P x,I e,int dep,bool root=false){int in=root?1:(t?sq(x,e):stri(x,e));
 if(in<0)return 0;if(!dep)return 1;int lo=0,hi=0,ou=0;
 for(int i=0;i<3;i++)if(i!=prev){I ee=e;P q=nxt(t,i,x,ee);if(prev<0&&(t?stri(q,ee):sq(q,ee))<0)++ou;int a=pt(1-t,i,q,ee,dep-1);if(fail)return 1;lo+=(a==2);hi+=(a>0);}
 if(lo>=2||(prev<0&&in>0&&!hi&&ou)){fail=true;reason=lo>=2?4:3;return 1;}
 if(lo)return 0;if(!hi&&in>0)return 2;return 1;
}
P qroot(P w,I&e){e=rc+ceildiv(rq*nup(w),D)+5;return c+mat(Q,1,w);}
int check(Box X,int lv){I m[5],r[5];for(int i=0;i<5;i++){m[i]=(X.l[i]+X.r[i])/2;r[i]=std::max(ab(X.l[i]-m[i]),ab(X.r[i]-m[i]));}
 Q=rot(m[0]);P bb=rot(m[1]);c={m[2],m[3]};dc=m[4];rq=2*r[0]+2;rb=2*r[1]+6;rd=r[4];rc=nup({r[2],r[3]});
 P axis=H.x==D?P{-zz,D/2}:P{0,-D};hu=mat(bb,1,{-axis.x,he*axis.y});
 const I ep=69*D/1000;
 const P dirs[]={{D/2,-zz},{zz,-D/2},{D,0},{zz,D/2},{D/2,zz}};
 if(sq({0,0},0)<0||sq({dc,0},rd)<0)return 1;
 for(P a:dirs){if(sq(scale(a,ep),3)<0)return 1;}
 for(int j=1;j<=3;j++){P a=scale(mat(bb,1,dirs[j]),-ep)+P{dc,0};if(sq(a,rd+5+ceildiv(2*r[1]*ep,D))<0)return 1;}
 for(P w:qq){I e;P q=qroot(w,e);if(stri({q.x,ab(q.y)},e)<0){P a=nxt(1,2,q,e);if(stri(a,e)<0)return 2;}}
 for(P x:ss){if(sq(x,2)<0){I e=2;P y=nxt(0,1,x,e);if(sq(y,e)<0){e=2;y=nxt(0,2,x,e);if(sq(y,e)<0)return 2;}}}
 I mx=std::max({rq*2/5,rb/2,rc,rd});
 if(mx<31*D/100||lv>=md){int k=std::min(dp,mx>12*D/100?2:mx>6*D/100?3:dp);fail=false;
  for(P x:ss){pt(0,-1,x,2,k,true);if(fail)return reason;}
  for(P w:qq){I e;P q=qroot(w,e);pt(1,-1,q,e,k,true);if(fail)return reason;}
 }
 return 0;
}
void go(Box X,int lv){++nodes;top=std::max(top,lv);int why=check(X,lv);if(why){count[why]++;return;}
 if(lv>=md){if(op++==0){printf("first open:");for(int i=0;i<5;++i)printf(" [%lld,%lld]",X.l[i],X.r[i]);puts("");fflush(stdout);}return;}
 int k=0;I weight[]={65,72,100,100,100};for(int i=1;i<5;++i)if((X.r[i]-X.l[i])*weight[i]>(X.r[k]-X.l[k])*weight[k])k=i;
 I q=(X.r[k]+X.l[k])/2;assert(X.l[k]<q&&q<X.r[k]);count[0]++;auto Y=X;Y.r[k]=q;X.l[k]=q;go(Y,lv+1);if(op>10)return;go(X,lv+1);
}
int run(int id){model=id;assert(0<=model&&model<8);
 zz=3632373;while((W)4*zz*zz>3*(W)D*D)--zz;while((W)4*(zz+1)*(zz+1)<=3*(W)D*D)++zz;
 side=2760000;auto good=[](I x){return (W)16*x*x*x*x<=(W)3*D*D*D*D;};while(!good(side))--side;while(good(side+1))++side;
 assert(4*(W)zz*zz<=3*(W)D*D&&4*(W)(zz+1)*(zz+1)>3*(W)D*D);
 assert(good(side)&&!good(side+1));assert(2*(W)(side+1)*(side+1)*1000000<(W)931*931*D*D);
 assert(3*1000000>=1732*1732); // tan(pi/12) < 0.268
 V[0]={0,0};V[1]={D,0};V[2]={D/2,zz};
 std::set<std::pair<I,I>> ua,ub;
 for(int n:{2,3,5,8}){for(int i=0;i<=n;i++)for(int j=0;j<=n-i;j++){P p={near((W)D*(2*i+j),2*n),near((W)zz*j,n)};if(ua.emplace(p.x,p.y).second)ss.push_back(p);}
 for(int i=0;i<=n;i++)for(int j=0;j<=n;j++){P p={near((W)side*(2*i-n),2*n),near((W)side*(2*j-n),2*n)};if(ub.emplace(p.x,p.y).second)qq.push_back(p);}}
 he=model&1?-1:1;int w=model>>2?2:1;H=V[3-w];bool swap=(model>>1)&1;off=swap?P{D/2,-zz}:P{D,0};
 if(w==1&&!swap){g={-D,0};ge=1;}if(w==1&&swap){g={-D/2,zz};ge=-1;}
 if(w==2&&!swap){g={-D/2,-zz};ge=-1;}if(w==2&&swap){g={D/2,zz};ge=1;}
 I m=ceildiv(466*D,1000),b=ceildiv(268*D,1000);Box X{{0,-b,-m,-m,2*(69*D/1000)},{D,b,m,m,ceildiv(931*D,1000)}};
 go(X,0);printf("model=%d nodes=%lld depth=%d unresolved=%lld split=%lld cap=%lld cover=%lld allzero=%lld twofull=%lld\n",model,nodes,top,op,count[0],count[1],count[2],count[3],count[4]);return op?1:0;
}
}
namespace Other {
P Q,c,Y[3],A[3],cent;int E[3];I rc,rq,ry;bool fail;int reason,model,md=40,ds=3;I count[6]{},nodes=0,op=0;int top=0;
I marginTri(P p){return std::min({2*D*p.y,2*zz*p.x-D*p.y,2*zz*(D-p.x)-D*p.y});}
int stri(P p,I e){I k=marginTri(p), slack=2*D*(e+2+ceildiv(ab(p.x)+D,D));return k>slack?1:k< -slack?-1:0;}
int sq(P p,I e){p=p-c;I len=nup(p);I k=side/2-std::max(ab(near((W)Q.x*p.x+(W)Q.y*p.y,D)),ab(near((W)Q.x*p.y-(W)Q.y*p.x,D)));
 I slack=e+rc+ceildiv(rq*len,D)+4;return k>slack?1:k< -slack?-1:0;}
P nxt(int t,int i,P x,I&e){if(!t){x=x-V[i];e+=ry+4+ceildiv(2*nup(x),D);return Y[i]+mat(A[i],E[i],x);}
 x=x-Y[i];e+=ry+4+ceildiv(2*nup(x),D);return V[i]+inv(A[i],E[i],x);}
int pt(int t,int prev,P x,I e,int dep,bool root=false){int in=root?1:(t?sq(x,e):stri(x,e));
 if(in<0)return 0;if(!dep)return 1;int lo=0,hi=0,ou=0;
 for(int i=0;i<3;i++)if(i!=prev){I ee=e;P q=nxt(t,i,x,ee);if(prev<0&&(t?stri(q,ee):sq(q,ee))<0)++ou;int a=pt(1-t,i,q,ee,dep-1);if(fail)return 1;lo+=(a==2);hi+=(a>0);}
 if(lo>=2||(prev<0&&in>0&&!hi&&ou)){fail=true;reason=lo>=2?4:3;return 1;}
 if(lo)return 0;if(!hi&&in>0)return 2;return 1;
}
P qroot(P w,I&e){e=rc+ceildiv(rq*nup(w),D)+5;return c+mat(Q,1,w);}
P unit(int k){k=(k%6+6)%6;const P W[6]={{D,0},{D/2,zz},{-D/2,zz},{-D,0},{-D/2,-zz},{D/2,-zz}};return W[k];}
int branch(Box X,int lv){
 I m[5],r[5];for(int i=0;i<5;i++){m[i]=(X.l[i]+X.r[i])/2;r[i]=std::max(ab(X.l[i]-m[i]),ab(X.r[i]-m[i]));}
 if(model<8){Q=rot(m[1]);rq=2*r[1]+2;c=cent+P{m[2],m[3]};rc=nup({r[2],r[3]})+2;ry=ceildiv(3*r[0],5)+4;
  for(int i=0;i<3;i++){Y[i]=cent+scale(V[i]-cent,m[0]);E[i]=(model>>i)&1?-1:1;A[i]=E[i]==1?P{D,0}:i==0?unit(1):i==1?unit(-1):unit(3);}
 }else{int u=model-8,j=u/8,rem[2],p=0;for(int k=0;k<3;k++)if(k!=j)rem[p++]=k;
  if((u>>2)&1)std::swap(rem[0],rem[1]);Q=unit(-j);rq=2;c=mat(Q,1,{side/2-m[0],side/2});rc=r[0]+6;ry=0;
  for(int i=0;i<3;i++){Y[i]={0,0};const int v=i==0?0:rem[i-1]-j;E[i]=i==0||!((u>>(i-1))&1)?1:-1;A[i]=unit(E[i]==1?v-2*i:v+1+2*i);}
 }
 const I ep=69*D/1000;
 for(int i=0;i<3;i++){if(sq(Y[i],ry)<0)return 1;
  for(int j=0;j<3;j++)if(i!=j){P q=Y[i]+scale(mat(A[i],E[i],V[j]-V[i]),ep);if(sq(q,ry+5)<0)return 1;}}
 for(P w:qq){I e;P q=qroot(w,e);bool ok=false;for(int i=0;i<3;i++){I f=e;P x=nxt(1,i,q,f);if(stri(x,f)>=0){ok=true;break;}}if(!ok)return 2;}
 for(P x:ss){bool ok=false;for(int i=0;i<3;i++){I e=2;P y=nxt(0,i,x,e);if(sq(y,e)>=0){ok=true;break;}}if(!ok)return 2;}
 I mx=std::max({rq*2/5,rc,ry});if(mx<31*D/100||lv>=md){int k=std::min(ds,mx>12*D/100?2:ds);
  fail=false;for(P x:ss){pt(0,-1,x,2,k,true);if(fail)return reason;}for(P w:qq){I e;P q=qroot(w,e);pt(1,-1,q,e,k,true);if(fail)return reason;}}
 return 0;
}
void go(Box X,int lv){nodes++;top=std::max(top,lv);int why=branch(X,lv);if(why){count[why]++;return;}if(lv>=md){if(op++==0){printf("first open");for(int i=0;i<4;i++)printf(" [%lld,%lld]",X.l[i],X.r[i]);puts("");fflush(stdout);}return;}
 I weight[]={65,65,100,100};int k=0;for(int i=1;i<4;i++)if((X.r[i]-X.l[i])*weight[i]>(X.r[k]-X.l[k])*weight[k])k=i;
 I q=(X.r[k]+X.l[k])/2;assert(X.l[k]<q&&q<X.r[k]);count[0]++;auto Y=X;Y.r[k]=q;X.l[k]=q;go(Y,lv+1);if(op>10)return;go(X,lv+1);
}
int run(int id){model=id;assert(0<=model&&model<32);
 zz=3632373;while((W)4*zz*zz>3*(W)D*D)--zz;while((W)4*(zz+1)*(zz+1)<=3*(W)D*D)++zz;
 side=2760000;auto good=[](I x){return (W)16*x*x*x*x<=(W)3*D*D*D*D;};while(!good(side))--side;while(good(side+1))++side;
 assert(4*(W)zz*zz<=3*(W)D*D&&4*(W)(zz+1)*(zz+1)>3*(W)D*D);
 assert(good(side)&&!good(side+1));assert(2*(W)(side+1)*(side+1)*1000000<(W)931*931*D*D);
 assert(3*1000000>=1732*1732); // tan(pi/12) < 0.268
 V[0]={0,0};V[1]={D,0};V[2]={D/2,zz};
 std::set<std::pair<I,I>> ua,ub;
 for(int n:{2,3,5,8}){for(int i=0;i<=n;i++)for(int j=0;j<=n-i;j++){P p={near((W)D*(2*i+j),2*n),near((W)zz*j,n)};if(ua.emplace(p.x,p.y).second)ss.push_back(p);}
 for(int i=0;i<=n;i++)for(int j=0;j<=n;j++){P p={near((W)side*(2*i-n),2*n),near((W)side*(2*j-n),2*n)};if(ub.emplace(p.x,p.y).second)qq.push_back(p);}}
cent={D/2,near(zz,3)};I rad=ceildiv(466*D,1000);Box X{};if(model<8)X={{2*(69*D/1000),0,-rad,-rad,0},{ceildiv(931*D,1000),D,rad,rad,0}};else X={{0,0,0,0,0},{side+1,0,0,0,0}};
 go(X,0);printf("model=%d nodes=%lld depth=%d unresolved=%lld split=%lld cap=%lld cover=%lld allzero=%lld twofull=%lld\n",model,nodes,top,op,count[0],count[1],count[2],count[3],count[4]);return op?1:0;
}
}
int main(int n,char**v){assert(n==3);int id=atoi(v[2]);if(v[1][0]=='p')return Pair::run(id);assert(v[1][0]=='o');return Other::run(id);}
