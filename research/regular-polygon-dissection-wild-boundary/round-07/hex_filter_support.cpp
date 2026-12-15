#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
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
// For triangle c=base, square/hex c=centre. all orientation/placement boxes cover the stated compact sets.
// Angular-bin filter. Each bin is either entirely certified impossible for d<=D,
// or retained (including every undecided bin). No candidate is inferred feasible.
int main(int argc,char**argv){
 int den=argc>1?atoi(argv[1]):200;int B=argc>2?atoi(argv[2]):32;int cap=argc>3?atoi(argv[3]):10000;assert(Q%B==0&&B%4==0);
 I d=(Q+den-1)/den;struct Node{::B b;I hint;};std::vector<I> rs;for(I r=Q/32;r<=5*Q;r+=Q/32)rs.push_back(r);
 printf("den,bin_scale,hex_bin,square_bin,status,tested\n");long long total=0;int excl=0,keep=0;
 for(int i=0;i<B/2;i++)for(int j=0;j<3*B/4;j++){
  ::B b{};b.u[0]=3*Q;b.l[2]=-d;b.u[2]=d;b.l[1]=i*Q/B;b.u[1]=(i+1)*Q/B;b.l[3]=j*Q/B;b.u[3]=(j+1)*Q/B;
  std::vector<Node> stack{{b,Q/2}};int tested=0;bool retained=false;
  while(!stack.empty()){
   auto node=stack.back();stack.pop_back();::B &x=node.b;tested++;I hint=node.hint;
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
