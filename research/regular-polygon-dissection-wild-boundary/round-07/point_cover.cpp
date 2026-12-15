// Exact outward interval arithmetic + finite point-cover constraints.
// g++ -O3 -std=c++17 point_cover.cpp -o cover
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <set>
#include <string>
#include <vector>
using namespace std;using I=int64_t;using W=__int128_t;using Bits=__uint128_t;
constexpr I Q=1LL<<24;
I fl(W a,W b){assert(b>0);W q=a/b,r=a%b;return q-(r<0);}I ce(W a,W b){return -fl(-a,b);}
I root(W n){I a=(I)sqrt((long double)n);while((W)(a+1)*(a+1)<=n)++a;while((W)a*a>n)--a;return a;}
struct R{I l,h;R(I x=0):l(x),h(x){}R(I a,I b):l(a),h(b){}bool good()const{return l<=h;}};
R operator+(R a,R b){return {a.l+b.l,a.h+b.h};}R operator-(R a,R b){return {a.l-b.h,a.h-b.l};}R operator-(R a){return {-a.h,-a.l};}
R operator*(R a,R b){W x=(W)a.l*b.l,y=(W)a.l*b.h,z=(W)a.h*b.l,w=(W)a.h*b.h;return{fl(min({x,y,z,w}),Q),ce(max({x,y,z,w}),Q)};}
R operator/(R a,R b){assert(b.l>0);I l=min({fl((W)a.l*Q,b.l),fl((W)a.l*Q,b.h),fl((W)a.h*Q,b.l),fl((W)a.h*Q,b.h)});I h=max({ce((W)a.l*Q,b.l),ce((W)a.l*Q,b.h),ce((W)a.h*Q,b.l),ce((W)a.h*Q,b.h)});return {l,h};}
R meet(R a,R b){return {max(a.l,b.l),min(a.h,b.h)};}
R rat(I a,I b){return {fl((W)a*Q,b),ce((W)a*Q,b)};}
using Tri=array<R,3>;
bool test(int N,int k,int j,int ap,R C,R U,int swap){R n(N*Q),K(k*Q),Z(j*Q/2),rt(root(3*(W)Q*Q),root(3*(W)Q*Q)+1),B=n/rt,half=rat(1,2),W0=(U*U+K*K)*half;auto source=[&](R x,R y){Tri A;array<R,3> Y{y,y+R(Q),-y};for(int i=0;i<3;i++){R dy=Y[i]-C;R a=(-W0-K*dy)/U-x,b=(-W0+U*dy)/K-x,c=(W0-K*dy)/U-x,d=(W0+U*dy)/K-x;A[i]={max(a.l,b.l),min(c.h,d.h)};}return A;};
 array<int,3> lab{};lab[2]=ap;int t=0;for(int i=0;i<3;i++)if(i!=ap)lab[t++]=i;if(swap)std::swap(lab[0],lab[1]);Tri domain;auto A=source(-B,Z),D=source(B,Z),E=source(R(0),Z+n);domain[lab[0]]=A[lab[0]];domain[lab[1]]=D[lab[1]];domain[lab[2]]=E[lab[2]];for(auto x:domain)if(!x.good())return false;
 vector<Tri> pts;int m=8;for(int a=0;a<=m;a++)for(int b=0;b<=m-a;b++)pts.push_back(source(B*rat(b-a,m),Z+n*rat(m-a-b,m)));
 for(int a=0;a<=m;a++)for(int b=0;b<=m;b++){R A=rat(2*a-m,2*m),B0=rat(2*b-m,2*m),x=A*U-B0*K,y=C+A*K+B0*U;array<R,3> fr{(y-Z)/n,(y-Z-R(Q))/n,(-y-Z)/n};Tri f;for(int i=0;i<3;i++){R a=meet(fr[i],R(0,Q));if(!a.good()){f[i]={1,0};continue;}R w=B*(R(Q)-a);f[i]={(x-w).l,(x+w).h};}pts.push_back(f);}
 assert(pts.size()<128);for(auto&v:pts){bool ok=false;for(int i=0;i<3;i++){v[i]=meet(v[i],domain[i]);ok|=v[i].good();}if(!ok)return false;}
 array<vector<Bits>,3> sets;for(int i=0;i<3;i++){vector<I> ends{domain[i].l};for(auto p:pts)if(p[i].good())ends.push_back(p[i].l),ends.push_back(p[i].h);for(I x:ends){Bits z=0;for(size_t l=0;l<pts.size();l++)if(pts[l][i].l<=x&&x<=pts[l][i].h)z|=(Bits(1)<<l);sets[i].push_back(z);}auto&v=sets[i];sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());vector<Bits> m;for(auto x:v){bool dominated=false;for(auto y:v)if(x!=y&&(x&y)==x){dominated=true;break;}if(!dominated)m.push_back(x);}v=move(m);}
 sort(sets.begin(),sets.end(),[](auto&a,auto&b){return a.size()<b.size();});Bits all=(Bits(1)<<pts.size())-1;for(auto x:sets[0])for(auto y:sets[1]){Bits need=all^(x|y);for(auto z:sets[2])if((need&z)==need)return true;}return false;
}
int main(int argc,char**argv){ifstream f(argc>1?argv[1]:"tri_survivors.csv");string line;getline(f,line);cout<<line<<",swap\n";long long count=0,remain=0;set<pair<int,int>> geoms;while(getline(f,line)){string s=line;replace(s.begin(),s.end(),',',' ');istringstream is(s);int N,k,j,ap;I l,r,ul,uu;is>>N>>k>>j>>ap>>l>>r>>ul>>uu;assert(is);for(int sw=0;sw<2;sw++){count++;if(test(N,k,j,ap,R(l,r),R(ul,uu),sw)){remain++;geoms.emplace(N,k);cout<<line<<','<<sw<<'\n';}}}cerr<<"tested="<<count<<" surviving="<<remain<<" geometries="<<geoms.size()<<"\n";for(auto [n,k]:geoms)cerr<<n<<','<<k<<' ';cerr<<'\n';}
