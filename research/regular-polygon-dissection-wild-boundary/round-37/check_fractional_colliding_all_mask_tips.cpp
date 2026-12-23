// Exact finite-certificate search: two coincident exclusive tips, all three tips in all finite masks.
// Usage: c++ -std=c++17 -O3 file.cpp -o probe; ./probe model [maxdepth] [deep-word-length].
// All geometry decisions are proved by outward integer enclosures. No floating point sign tests.
// sqrt(double) is solely a hint: nup verifies the defining square inequalities as integers.
// build without -DNDEBUG: the domain/constant checks are part of the verifier.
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
P Q,c,hu,H,g,off;int ge,he;I rd,rb,rc,rq,dc; bool fail;int reason,model,md=40,dp=4;I count[8]{},nodes=0,op=0;int top=0;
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
 if(in<0)return 0;if(!dep)return 1;int lo=0,hi=0;
 for(int i=0;i<3;i++)if(i!=prev){I ee=e;P q=nxt(t,i,x,ee);int a=pt(1-t,i,q,ee,dep-1);if(fail)return 1;lo+=(a==2);hi+=(a>0);}
 if(lo>=2||(prev<0&&in>0&&!hi)){fail=true;reason=lo>=2?4:3;return 1;}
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
int main(int ac,char**av){assert(ac>=2);model=atoi(av[1]);if(ac>2)md=atoi(av[2]);if(ac>3)dp=atoi(av[3]);assert(0<=model&&model<8);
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