#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <fstream>
#include <sstream>
#include <string>
using I=int64_t; using W=__int128_t;
constexpr I Q=1LL<<24, M=1LL<<26;
I root(W n){ I a=(I)std::sqrt((long double)n);while((W)(a+1)*(a+1)<=n)++a;while((W)a*a>n)--a;return a; }
I rt3=root(3*(W)Q*Q);
struct B{I l[4],u[4];};
struct Shape { I c, v[6]; int n; I e; bool tri;};
// Every approximating vertex height differs by at most e/Q from all shapes in box.
Shape shape(B const&b,int which,int pair){
 Shape z{}; int j=which?2:0; I c=(b.l[j]+b.u[j])/2; I ce=std::max(c-b.l[j],b.u[j]-c); z.c=c;
 if(!which&&pair==3){z.tri=true; z.n=3;z.v[0]=z.v[1]=c;z.v[2]=c+rt3/2;z.e=ce+2;return z;}
 I t=(b.l[j+1]+b.u[j+1])/2; I te=std::max(t-b.l[j+1],b.u[j+1]-t); I co=root((W)Q*Q-(W)t*t);
 if(which){I s=root((W)rt3*Q*(pair==3?1:6)/4); I p=(W)s*co/Q,q=(W)s*t/Q;
  z.n=4; z.v[0]=c+(p+q)/2;z.v[1]=c+(p-q)/2;z.v[2]=2*c-z.v[0];z.v[3]=2*c-z.v[1];
  // s<2; derivative of half(p+q) < 3 for t<=3/4. quantization error < 8 units
  z.e=ce+3*te+8;
 }else {I y=(W)rt3*t/Q; I u=(co+y)/2,v=(co-y)/2;z.n=6; z.v[0]=c+co;z.v[1]=c+u;z.v[2]=c-v;z.v[3]=c-co;z.v[4]=c-u;z.v[5]=c+v;
 z.e=ce+2*te+5;}
 return z;
}
// Exact floor of M times CDF for a triangle with integer vertex heights.
I triCDF(I a,I b,I c,I x){if(a>b)std::swap(a,b);if(b>c)std::swap(b,c);if(a>b)std::swap(a,b);if(x<=a)return 0;if(x>=c)return M;if(x<=b){return (W)M*(x-a)*(x-a)/((W)(b-a)*(c-a));}return M-((W)M*(c-x)*(c-x)+(W)(c-b)*(c-a)-1)/((W)(c-b)*(c-a));}
// numerator for folded probability, error at most n units of M (two floors per triangle difference).
I fold(Shape const&z,I r){if(r<=0)return 0; if(z.tri)return triCDF(z.v[0],z.v[1],z.v[2],r)-triCDF(z.v[0],z.v[1],z.v[2],-r);I s=0;for(int i=0;i<z.n;i++)s+=triCDF(z.c,z.v[i],z.v[(i+1)%z.n],r)-triCDF(z.c,z.v[i],z.v[(i+1)%z.n],-r);return s/z.n;}
I maxabs(Shape const&z){I a=0;for(int i=0;i<z.n;i++)a=std::max(a,(I)llabs(z.v[i]));return a;}
W mom2(I a,I b,I c){return (W)a*a+(W)b*b+(W)c*c+(W)a*b+(W)a*c+(W)b*c;}
I rms(Shape const&z){W n=0;if(z.tri)return root(mom2(z.v[0],z.v[1],z.v[2])/6);for(int i=0;i<z.n;i++)n+=mom2(z.c,z.v[i],z.v[(i+1)%z.n]);return root(n/(6*z.n));}
bool quick(Shape const&a,Shape const&b,I d){I e=a.e+b.e+d;return llabs(maxabs(a)-maxabs(b))>e || llabs(rms(a)-rms(b))>e+2;}
// Bound exact candidate F_P(r) via F_approx(r+-e), error <2/M after averaging/truncation.
bool check(Shape const&a,Shape const&b,I d,I r){return fold(a,r-a.e)>fold(b,r+d+b.e)+4 || fold(b,r-b.e)>fold(a,r+d+a.e)+4;}

// Symmetric central/tail Hall cuts with a one-sided allowance for the upward move.
I cdf(Shape const&z,I r){I s=0;for(int j=0;j<z.n;j++)s+=triCDF(z.c,z.v[j],z.v[(j+1)%z.n],r);return s/z.n;}
I band(Shape const&z,I l,I r){return r<=l?0:cdf(z,r)-cdf(z,l);}
I low(Shape const&z,I l,I r){return band(z,l+z.e,r-z.e);}
I high(Shape const&z,I l,I r){return band(z,l-z.e,r+z.e);}
Shape refl(Shape z){z.c=-z.c;for(int i=0;i<z.n;i++)z.v[i]=-z.v[i];return z;}
bool signedcut(Shape const&a,Shape const&b,I d,I r){
 if(low(a,-r,r)>high(b,-r,r+d)+4||low(b,-r,r)>high(a,-r-d,r)+4)return true;
 if(2*r>=d&&(low(b,-r+d,r)>high(a,-r,r)+4||low(a,-r,r-d)>high(b,-r,r)+4))return true;
 return false;
}
// For an arbitrary source interval [l,r], its possible image neighbourhood is contained in
// [l,r+D] union [-r,-l]. For the inverse use [l-D,r] union [-r,-l].
I unionhigh(Shape const&z,I l,I r,I L,I R){l-=z.e;r+=z.e;L-=z.e;R+=z.e;if(l>L){std::swap(l,L);std::swap(r,R);}if(r>=L)return band(z,l,std::max(r,R));return band(z,l,r)+band(z,L,R);}
bool intervalcut(Shape const&a,Shape const&b,I d,I l,I r){if(l>=r)return false;return low(a,l,r)>unionhigh(b,l,r+d,-r,-l)+6||low(b,l,r)>unionhigh(a,l-d,r,-r,-l)+6;}
bool support(Shape const&a,Shape const&b,I d){I al=a.v[0],ar=al,bl=b.v[0],br=bl;for(int i=1;i<a.n;i++)al=std::min(al,a.v[i]),ar=std::max(ar,a.v[i]);for(int i=1;i<b.n;i++)bl=std::min(bl,b.v[i]),br=std::max(br,b.v[i]);I E=a.e+b.e;
 return br>std::max(ar+d,-al)+E||bl<std::min(al,-ar)-E||ar>std::max(br,-bl)+E||al<std::min(bl-d,-br)-E;
}
// Exclude all sign combinations for two central-symmetric parents. Each test can use a different radius/interval.
bool signedall(Shape a,Shape b,I d,const std::vector<I>&rs){
 for(int sg=0;sg<4;sg++){Shape A=sg&1?refl(a):a,B=sg&2?refl(b):b;bool ok=support(A,B,d);
 if(!ok){for(I r:rs){if(signedcut(A,B,d,r)){ok=true;break;}}}
 if(!ok){for(auto z:{A,B}){for(int k=0;k<z.n;k++){I r=llabs(z.v[k]);if(signedcut(A,B,d,r)){ok=true;break;}}if(ok)break;}}

 if(!ok)return false;
 }return true;
}

I fl(W n,I d){return n>=0?n/d:-((-n+d-1)/d);}I ce(W n,I d){return -fl(-n,d);}
bool linle(I a,W b,I &l,I &h){ // necessary relaxed inequality a*c+b<=0, continuous c in integer units
 if(a==0)return b<=0;
 if(a>0)h=std::min(h,ce(-b,a));else l=std::max(l,fl(b,-a));
 return l<=h;
}
// Refine centre interval from nonempty id/h and actual W-infinity vertical transport.
bool moment_shrink(B &x,I d){
 B z=x;z.l[0]=z.u[0]=z.l[2]=z.u[2]=0;auto ac=shape(z,0,6),bc=shape(z,1,6);
 I H=maxabs(ac),S=maxabs(bc),ee=ac.e+bc.e;
 I zl=H-S+x.l[2]-ee,zh=H-S+x.u[2]+ee;
 // c_Q=c_H+z>=0, and c_H+c_Q<=H_H+H_Q from both id and h overlaps.
 x.l[0]=std::max(x.l[0],-zh);x.u[0]=std::min(x.u[0],S+bc.e+ce(-x.l[2],2));
 if(x.l[0]>x.u[0])return false;
 // Delta= sqrt(3)/8-5/24; E|Y|+E|Z|<=2c+z+1.
 W DL=((W)3*rt3*Q-(W)5*Q*Q)/24;
 // directed round (DL positive)
 W DH=((W)3*(rt3+1)*Q-(W)5*Q*Q+23)/24;
 W z2l=(zl<=0&&zh>=0)?0:std::min((W)zl*zl,(W)zh*zh),z2h=std::max((W)zl*zl,(W)zh*zh);
 if(!linle(2*(zl-d),z2l+DL-(W)d*(zh+Q),x.l[0],x.u[0]))return false;
 if(!linle(-2*(zh+d),-z2h-DH-(W)d*(zh+Q),x.l[0],x.u[0]))return false;
 return x.l[0]<=x.u[0];
}
// For triangle c=base, square/hex c=centre. all orientation/placement boxes cover the stated compact sets.
// Angular-bin filter. Each bin is either entirely certified impossible for d<=D,
// or retained (including every undecided bin). No candidate is inferred feasible.
int main(int argc,char**argv){
 int den=argc>1?atoi(argv[1]):200;int B=argc>2?atoi(argv[2]):32;int cap=argc>3?atoi(argv[3]):10000;assert(Q%B==0&&B%4==0);
 I d=(Q+den-1)/den;struct Node{::B b;I hint;};std::vector<I> rs;for(I r=Q/32;r<=4*Q;r+=Q/32)rs.push_back(r);
 bool old[16][24]={};if(argc>4){std::ifstream ff(argv[4]);std::string line;std::getline(ff,line);while(std::getline(ff,line)){std::replace(line.begin(),line.end(),',',' ');std::istringstream ss(line);int de,bs,i,j;std::string stat;ss>>de>>bs>>i>>j>>stat;assert(bs==32);if(de<=den&&stat=="excluded")old[i][j]=true;}}
 printf("den,bin_scale,hex_bin,square_bin,status,tested\n");long long total=0;int excl=0,keep=0;
 for(int i=0;i<B/2;i++)for(int j=0;j<3*B/4;j++){
  if(old[i*32/B][j*32/B]){printf("%d,%d,%d,%d,excluded,0\n",den,B,i,j);excl++;continue;}
  ::B b{};b.u[0]=3*Q;b.l[2]=-d;b.u[2]=d;b.l[1]=i*Q/B;b.u[1]=(i+1)*Q/B;b.l[3]=j*Q/B;b.u[3]=(j+1)*Q/B;
  std::vector<Node> stack{{b,Q/2}};int tested=0;bool retained=false;
  while(!stack.empty()){
   auto node=stack.back();stack.pop_back();::B &x=node.b;tested++;I hint=node.hint;
   if(!moment_shrink(x,d))continue;
   // Support difference determines square centre from hex centre, two phases, and an error in [-D,D].
   ::B z=x;z.l[0]=z.u[0]=z.l[2]=z.u[2]=0;
   auto ac=shape(z,0,6),bc=shape(z,1,6);
   I H=maxabs(ac),S=maxabs(bc),ee=ac.e+bc.e;
   ::B actual=x;actual.l[2]=std::max((I)0,x.l[0]+H-S+x.l[2]-ee);actual.u[2]=std::min(3*Q,x.u[0]+H-S+x.u[2]+ee);
   if(actual.l[2]>actual.u[2])continue;
   auto a=shape(actual,0,6),b=shape(actual,1,6);bool ok=false;
   if(quick(a,b,d)||check(a,b,d,hint))ok=true;
   if(!ok){for(auto z:{a,b}){for(int k=0;k<z.n;k++){I r=llabs(z.v[k]);if(check(a,b,d,r)){ok=true;hint=r;break;}}if(ok)break;}}
   if(!ok){for(I r:rs)if(check(a,b,d,r)){ok=true;hint=r;break;}}
   if(!ok&&a.e+b.e<Q/16&&signedall(a,b,d,rs))ok=true;
   if(ok)continue;
   int k=0;I sz=-1;for(int t=0;t<4;t++){I w=(x.u[t]-x.l[t])*(t%2?(t==1?2:3):1);if(w>sz){sz=w;k=t;}}
   if(tested>=cap||sz<Q/4096){retained=true;break;}
   I m=(x.l[k]+x.u[k])/2;if(m==x.l[k]||m==x.u[k]){retained=true;break;}
   ::B y=x;x.u[k]=m;y.l[k]=m;stack.push_back({x,hint});stack.push_back({y,hint});
  }
  total+=tested;if(retained)keep++;else excl++;
  printf("%d,%d,%d,%d,%s,%d\n",den,B,i,j,retained?"retained":"excluded",tested);fflush(stdout);
 }
 fprintf(stderr,"excluded=%d retained=%d total=%lld\n",excl,keep,total);
}
