// Independent finite profile audit: exact integer tests only.
#include <bits/stdc++.h>
using namespace std; using U=uint32_t; using L=long long;
struct Edge{int a,b,r,s,g;};
struct Block{U mask,cross;int h;};
struct Opt{int j,rev;};
struct DSU{int p[32];DSU(){iota(p,p+32,0);}int f(int x){while(p[x]!=x)x=p[x];return x;}void join(int a,int b){a=f(a);b=f(b);if(a!=b)p[a]=b;}};
struct Model{
 int pass,n,m,r,ng=0,id; vector<int>d,c,ends; vector<Edge> e; vector<U> inc; vector<vector<Block>> bl; vector<Block> cover; int bi[32],limit[32]; U all,leaves; vector<Opt> allowed[24]; vector<array<int,3>> pairs; L nc=0,np=0,nt=0,nd=0,nb=0; int survived=0; unordered_map<string,bool> memo; vector<array<int,9>> duals; vector<int> score;
 // side ratio b = 2 / fourth-root(3), so 3/2 < b < 2. For -3<=u<=3,-4<=v<=4,
 // sign of ub+v is constant in that open interval (all relevant rational roots are endpoints or outside).
 int sgscore(int u,int v){int x=3*u+2*v,y=2*u+v;if(x>=0&&y>=0)return (x||y)?1:0;if(x<=0&&y<=0)return -1;cerr<<"unexpected score "<<u<<","<<v<<"\n";abort();}
 void prepare(){all=(1u<<n)-1;leaves=(1u<<m)-1;inc.assign(n,0);ends.assign(n,0);for(int i=0;i<m;i++){auto E=e[i];inc[E.a]|=1u<<i;inc[E.b]|=1u<<i;ends[E.a]++;ends[E.b]++;ng=max(ng,E.g+1);}bl.resize(n);vector<int16_t> sc(1u<<n),de(1u<<n),en(1u<<n);vector<U> cr(1u<<n);for(U b=1;b<=all;b++){int i=__builtin_ctz(b);U a=b&(b-1);sc[b]=sc[a]+c[i];de[b]=de[a]+d[i]-2;en[b]=en[a]+ends[i];cr[b]=cr[a]^inc[i];if(sc[b]||de[b]<-2||de[b]%2)continue;int inside=(en[b]-__builtin_popcount(cr[b]))/2;if(inside%2)continue;bl[i].push_back({b,cr[b],2+de[b]/2});}
 int num=1;for(int i=0;i<r;i++)num*=3;for(int k=0;k<num;k++){int z=k,u=0,v=0;array<int,9> a{};for(int i=0;i<r;i++){a[i]=z%3-1;z/=3;if(i<3)u+=a[i];else if(i<7)v+=a[i];}int s=sgscore(u,v);if(s<=0){duals.push_back(a);score.push_back(s);}}
 }
 bool metric(){ // true means NOT refuted. A ternary dual is an exact certificate.
   vector<pair<int,int>> cols;for(auto p:pairs){auto a=e[p[0]],b=e[p[1]];int x=2*a.r+(a.s==1),y=2*b.r+(b.s==1);if(x>y)swap(x,y);cols.push_back({x,y});}sort(cols.begin(),cols.end());cols.erase(unique(cols.begin(),cols.end()),cols.end());string key;for(auto [x,y]:cols){key.push_back(x);key.push_back(y);}auto it=memo.find(key);if(it!=memo.end())return it->second;
   // Quick one-coordinate certificate, then all ternary duals (nonpositive demand).
   for(size_t i=0;i<duals.size();i++){bool ok=true,pos=false;auto &a=duals[i];for(auto [x,y]:cols){int v=(x%2?1:-1)*a[x/2]+(y%2?1:-1)*a[y/2];if(v<0){ok=false;break;}pos|=v>0;}if(ok&&(score[i]<0||pos)){memo.emplace(key,false);return false;}}
   memo.emplace(key,true);return true;
 }
 bool palette(DSU &z){int cnt[32]={}; U seen=0;for(int i=0;i<n;i++)if(ends[i]){int k=z.f(i);if(!(seen>>k&1)){seen|=1u<<k;cnt[bi[i]]++;if(cnt[bi[i]]>limit[bi[i]])return false;}}return true;}
 bool possiblePalette(DSU &z,U rem){int cnt[32]={},slots[32]={};U seen=0;for(int i=0;i<n;i++)if(ends[i]){int k=z.f(i);if(!(seen>>k&1)){seen|=1u<<k;cnt[bi[i]]++;}}for(U a=rem;a;a&=a-1){int j=__builtin_ctz(a);slots[bi[e[j].a]]++;slots[bi[e[j].b]]++;}for(int i=0;i<(int)cover.size();i++)if(cnt[i]-slots[i]/2>limit[i])return false;return true;}
 bool recPair(U rem,DSU z,DSU groups,bool half,bool anchor){
   bool connected=true;for(int g=1;g<ng;g++)if(groups.f(g)!=groups.f(0))connected=false;
   if(half&&anchor&&connected)return false; // all completions have all three sufficient events
   if(!rem){np++;if(!palette(z))return false;nt++;if(!metric())return false;nd++;if(survived<3){cerr<<"SURVIVOR model "<<id<<" pass "<<pass<<" half "<<half<<" anchor "<<anchor<<" conn "<<connected<<"\ncover ";for(auto b:cover)cerr<<b.mask<<":"<<b.h<<" ";cerr<<"\npairs ";for(auto p:pairs)cerr<<p[0]<<","<<p[1]<<","<<p[2]<<" ";cerr<<"\n";}survived++;return true;}
   if(!possiblePalette(z,rem))return false;
   int a=-1,mi=100;for(U q=rem;q;q&=q-1){int i=__builtin_ctz(q),k=0;for(auto o:allowed[i])if(rem>>o.j&1)k++;if(k<mi){a=i;mi=k;if(!k)return false;}}
   auto A=e[a];for(auto o:allowed[a])if(rem>>o.j&1){int b=o.j;auto B=e[b];int x=o.rev?B.b:B.a,y=o.rev?B.a:B.b;DSU nz=z,ngs=groups;nz.join(A.a,x);nz.join(A.b,y);ngs.join(A.g,B.g);pairs.push_back({a,b,o.rev});bool h=half||(A.g==0&&B.g==0&&A.r==B.r&&o.rev);bool an=anchor||(A.g<2&&A.g==B.g&&!o.rev);recPair(rem^(1u<<a)^(1u<<b),nz,ngs,h,an);pairs.pop_back();}
   return false;
 }
 void checkCover(){bool pos=false;for(int j=0;j<(int)cover.size();j++){auto b=cover[j];limit[j]=b.h;if(b.h>1){for(U a=b.mask;a;a&=a-1)if(ends[__builtin_ctz(a)])pos=true;}for(U a=b.mask;a;a&=a-1)bi[__builtin_ctz(a)]=j;}if(!pos)return;nc++;
 for(int i=0;i<m;i++){allowed[i].clear();for(int j=0;j<m;j++)if(i!=j)for(int rev=0;rev<2;rev++){auto A=e[i],B=e[j];int x=rev?B.b:B.a,y=rev?B.a:B.b;if(bi[A.a]!=bi[x]||bi[A.b]!=bi[y])continue;if((A.a==x&&limit[bi[x]]==1)||(A.b==y&&limit[bi[y]]==1))continue;allowed[i].push_back({j,rev});}if(allowed[i].empty())return;}
 nb++;recPair(leaves,DSU(),DSU(),false,false);}
 void recCover(U rem){if(!rem){checkCover();return;}int i=__builtin_ctz(rem);for(auto b:bl[i])if((b.mask&rem)==b.mask){bool ok=true;for(auto q:cover)if(__builtin_popcount(b.cross&q.cross)%2){ok=false;break;}if(ok){cover.push_back(b);recCover(rem^b.mask);cover.pop_back();}}}
};
int main(int argc,char**argv){ios::sync_with_stdio(false);cin.tie(nullptr);int id=0;long long counts[3]={},cov[3]={},p[3]={},tr[3]={},s[3]={};int maxpass=argc>1?atoi(argv[1]):2;while(true){Model M;if(!(cin>>M.pass>>M.n>>M.m>>M.r))break;M.id=id++;M.d.resize(M.n);M.c.resize(M.n);M.e.resize(M.m);for(int &x:M.d)cin>>x;for(int &x:M.c)cin>>x;for(auto &a:M.e)cin>>a.a>>a.b>>a.r>>a.s>>a.g;if(M.pass>maxpass)continue;M.prepare();M.recCover(M.all);counts[M.pass]++;cov[M.pass]+=M.nc;p[M.pass]+=M.np;tr[M.pass]+=M.nt;s[M.pass]+=M.survived;if(id%20==0)cerr<<"processed "<<id<<" models\n";if(M.survived)cout<<"model "<<M.id<<" survivors "<<M.survived<<"\n";}for(int i=0;i<=maxpass;i++)cout<<"pass "<<i<<" models "<<counts[i]<<" covers "<<cov[i]<<" complete missing-event pairings "<<p[i]<<" palette-ok "<<tr[i]<<" survivors "<<s[i]<<"\n";}
