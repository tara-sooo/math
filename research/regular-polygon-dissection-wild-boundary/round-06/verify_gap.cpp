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
int main(int argc,char**argv){int pair=atoi(argv[1]);I d=(Q+atoll(argv[2])-1)/atoll(argv[2]);B b{};b.l[0]=pair==3?-2*Q:0;b.u[0]=pair==3?2*Q:3*Q;b.u[1]=pair==3?0:Q/2;b.u[2]=pair==3?2*Q:3*Q;b.u[3]=3*Q/4;
 struct Node{B b; I hint;};std::vector<Node> stack{{b,Q/2}};long long tested=0,leaves=0;I maxdepth=0;std::vector<I> rs;for(I r=Q/32;r<=5*Q;r+=Q/32)rs.push_back(r);
 while(!stack.empty()){auto node=stack.back();stack.pop_back();B &x=node.b;auto a=shape(x,0,pair),b=shape(x,1,pair);tested++;bool ok=false;I hint=node.hint;
 // test inherited most useful witness then absolute vertex heights and sample grid
 if(quick(a,b,d))ok=true;
 if(!ok&&check(a,b,d,hint))ok=true;
 if(!ok){for(auto z:{a,b}){for(int j=0;j<z.n;j++){I r=llabs(z.v[j]);if(check(a,b,d,r)){ok=true;hint=r;break;}}if(ok)break;}}
 if(!ok){for(I r:rs)if(check(a,b,d,r)){ok=true;hint=r;break;}}
 if(ok){leaves++;continue;}
 int j=0; I sz=-1;for(int i=0;i<4;i++){I w=(x.u[i]-x.l[i])*(i%2?(i==1?2:3):1);if(w>sz){sz=w;j=i;}}
 if(sz<=1){printf("FAIL %lld\n",tested);for(int i=0;i<4;i++)printf("%.9f %.9f\n",(double)x.l[i]/Q,(double)x.u[i]/Q);return 1;}
 I m=(x.l[j]+x.u[j])/2; if(m==x.l[j]||m==x.u[j]){printf("FAIL discrete\n");return 1;}B y=x;x.u[j]=m;y.l[j]=m;stack.push_back({x,hint});stack.push_back({y,hint});
 if(tested%100000==0)fprintf(stderr,"%d %lld leaves=%lld stack=%zu\n",pair,tested,leaves,stack.size());
 }
 printf("CERTIFIED pair=%d d=%lld/%lld tested=%lld leaves=%lld\n",pair,(long long)d,(long long)Q,tested,leaves);
}
