// Exact interval certificate for projected Hall, triangle-square. g++ -O3 -std=c++17
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cmath>
#include <iostream>
#include <map>
#include <queue>
#include <set>
#include <tuple>
#include <vector>
using namespace std;using I=int64_t;using W=__int128_t;
constexpr I Q=1LL<<24,M=1LL<<30;
I root(W n){assert(n>=0);I a=(I)sqrt((long double)n);while((W)(a+1)*(a+1)<=n)++a;while((W)a*a>n)--a;return a;}
I ceildiv(W n,W d){assert(n>=0&&d>0);return (n+d-1)/d;}
struct Edge{int to,rev;I cap;};struct Flow{vector<vector<Edge>> e; vector<int> lev,it;Flow(int n):e(n),lev(n),it(n){} void add(int a,int b,I c){Edge x{b,(int)e[b].size(),c},y{a,(int)e[a].size(),0};e[a].push_back(x);e[b].push_back(y);} bool bfs(int s,int t){fill(lev.begin(),lev.end(),-1);queue<int>q;q.push(s);lev[s]=0;while(!q.empty()){int i=q.front();q.pop();for(auto x:e[i])if(x.cap&&lev[x.to]<0)lev[x.to]=lev[i]+1,q.push(x.to);}return lev[t]>=0;} I dfs(int s,int t,I f){if(s==t)return f;for(int&i=it[s];i<(int)e[s].size();i++){Edge &x=e[s][i];if(x.cap&&lev[x.to]==lev[s]+1){I r=dfs(x.to,t,min(f,x.cap));if(r){x.cap-=r;e[x.to][x.rev].cap+=r;return r;}}}return 0;} I solve(int s,int t){I z=0;while(bfs(s,t)){fill(it.begin(),it.end(),0);while(I f=dfs(s,t,1LL<<60))z+=f;}return z;}};
// Formal level n+sign*t. Endpoints t=0 and t=1/2 use limits from the interior, never identify the two slots.
struct Model{vector<I> src,Y;vector<array<int,3>> dest;I total=0;int N,k;I ul,uu;Model(int N_,int k_,I z,I t,int approach,I ul_,I uu_):N(N_),k(k_),ul(ul_),uu(uu_){map<pair<int,int>,int> mp;for(int n=-4*N-4;n<=4*N+4;n++)for(int s:{-1,1}){I y=n*Q+s*t;bool inside=(y>z||(y==z&&s*approach>0))&&y<z+N*Q;if(!inside)continue;I cap=(W)M*(z+N*Q-y)/(N*Q);if(!cap)continue;src.push_back(cap);total+=cap;array<int,3>a;int j=0;for(auto key:{make_pair(n,s),make_pair(n+1,s),make_pair(-n,-s)}){auto p=mp.emplace(key,(int)Y.size());if(p.second)Y.push_back(key.first*Q+key.second*t);a[j++]=p.first->second;}dest.push_back(a);}}
 bool excludes(I l,I r)const{int m=src.size(),n=Y.size(),S=m+n,T=S+1;Flow f(T+1);for(int i=0;i<m;i++){f.add(S,i,src[i]);for(int j:dest[i])f.add(i,m+j,total);}for(int j=0;j<n;j++){I dist=max({l-Y[j],Y[j]-r,(I)0});I h2=min({2*k*Q,2*uu,max((I)0,k*Q+uu-2*dist)});I cap=ceildiv((W)M*N*h2,(W)4*k*ul);f.add(m+j,T,cap);}return f.solve(S,T)<total;}
};
int main(int argc,char**argv){int stop=argc>1?atoi(argv[1]):34;I rt=root(3*(W)Q*Q);long long geoms=0,pre=0,boxes=0,surv=0,branches=0;set<pair<int,int>> rem;cout<<"N,k,j,apex_label,c_lo_Q,c_hi_Q,U_lo_Q,U_hi_Q\n";for(int N=2;N<=stop;N++)for(int k=1;3LL*k*k*k*k<1LL*N*N*N*N;k++){geoms++;I ul=root((W)N*N*Q*Q*Q/(rt+1)-(W)k*k*Q*Q);I uu=root((W)N*N*Q*Q*Q/rt-(W)k*k*Q*Q)+1;assert(ul>0);I Wlo=(k*Q+ul)/2,Whi=(k*Q+uu+1)/2;for(int j=-4*N;j<=4*N;j++){I z=j*Q/2;vector<tuple<int,I,I>> ints;for(int ap=0;ap<3;ap++){I vy[3]={z,z+Q,-z};vy[ap]=(ap==2?-z-N*Q:z+N*Q+(ap==1?Q:0));I lo=*max_element(vy,vy+3)-Whi,hi=*min_element(vy,vy+3)+Whi;lo=max(lo,min({z,z+Q,-z-N*Q})+Wlo);hi=min(hi,max({z+N*Q,z+N*Q+Q,-z})-Wlo);if(lo<=hi)ints.emplace_back(ap,lo,hi);}if(ints.empty())continue;pre++;vector<Model> mods;for(auto [t,sg]:{make_pair((I)0,1),make_pair(Q/2,-1),make_pair(Q/4,0),make_pair(Q/8,0),make_pair(3*Q/8,0)})mods.emplace_back(N,k,z,t,sg,ul,uu);for(auto [ap,l,r]:ints){branches++;vector<pair<I,I>> stack{{l,r}};while(!stack.empty()){auto [lo,hi]=stack.back();stack.pop_back();boxes++;bool ex=false;for(auto& m:mods)if(m.excludes(lo,hi)){ex=true;break;}if(ex)continue;if(hi-lo<=Q/512){cout<<N<<','<<k<<','<<j<<','<<ap<<','<<lo<<','<<hi<<','<<ul<<','<<uu<<'\n';surv++;rem.emplace(N,k);continue;}I mid=(lo+hi)/2;stack.emplace_back(lo,mid);stack.emplace_back(mid,hi);}}}cerr<<"done "<<N<<","<<k<<" geoms="<<geoms<<" survivors="<<rem.size()<<" boxes="<<boxes<<"\n";}cerr<<"TOTAL geoms="<<geoms<<" prelim_j="<<pre<<" branches="<<branches<<" boxes="<<boxes<<" survivor_boxes="<<surv<<" survivor_geometries="<<rem.size()<<"\n";for(auto [n,k]:rem)cerr<<n<<","<<k<<" ";cerr<<"\n";}
