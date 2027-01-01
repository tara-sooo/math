// Enumerate a rigorously exhaustive table of the first and last edge (including their full directions and lengths).
#define main grid_verifier_unused_main
#include "verify_grid_chains.cpp"
#undef main
#include <unordered_map>
#include <fstream>
#include <cstring>
using std::vector;
std::unordered_map<U,std::pair<int,int>> Tgt;
vector<vector<uint32_t>> signatures;
std::array<int,MAXN> word;
int turnCode(int k,int r){return ((k/3+r)%8)*3+k%3;}
void recordPath(int n){
 auto it=Tgt.find(encode(pos[n]));if(it==Tgt.end())return;
 int r=it->second.second,idx=it->second.first;
 int a=turnCode(word[0],r),c=turnCode(word[n-1],(r+4)%8);
 // a points out from the origin, c back from the terminal endpoint.
 signatures[idx].push_back(a+32*c);
}
void dfsPaths(int n,int prev){cnt[n]++;recordPath(n);if(n==MAXN)return;
 for(int k=0;k<24;k++){int dir=k/3;if((dir+4)%8==prev)continue;
  Pt b=add(pos[n],steps[k]);bool ok=true;for(int j=0;j<n;j++)if(tooFar(pos[j],b)){ok=false;break;}
  if(!ok)continue;
  for(int j=0;j<n-1;j++)if(meet(pos[j],pos[j+1],dirAt[j],pos[n],b,dir)){ok=false;break;}
  if(ok){pos[n+1]=b;dirAt[n]=dir;word[n]=k;dfsPaths(n+1,dir);}
 }}
using W=std::array<int,8>;
W rotVec(const W&w){W a;for(int k=0;k<=1;k++){int off=4*k,sg=k?1:-1;
 int P[4];for(int j=0;j<4;j++)P[j]=w[j]+sg*w[4+j];
 assert(P[0]%2==0 && P[2]%2==0);a[off]=P[1];a[off+1]=P[0]/2;a[off+2]=P[3];a[off+3]=P[2]/2;
 }return a;}
U code(const W&w){U a=0;for(int j:w){assert(-64<=j&&j<64);a=(a<<7)|U(j+64);}return a;}
int main(int argc,char**argv){if(argc!=3)return 1;init();std::ifstream f(argv[1]);W v;
 for(int i,k;f>>i>>k;){assert(i==int(signatures.size())&&k==0);signatures.emplace_back();
  for(int &a:v)f>>a;int r=0;W w=v;
  do{assert(!Tgt.count(code(w)));Tgt[code(w)]={i,(8-r)%8};w=rotVec(w);r++;}while(r<8);
  assert(w==v);
 }assert(!signatures.empty());for(int k=0;k<3;k++){pos[1]=steps[k];word[0]=k;dirAt[0]=0;dfsPaths(1,0);}
 assert(cnt[25]==64&&cnt[26]==0);
 // Little-endian append: explicit bytes, independent of host.
 std::ofstream g(argv[2],std::ios::binary);auto write=[&](uint32_t u){for(int b=0;b<4;b++)g.put(char((u>>(8*b))&255));};
 write(signatures.size());size_t total=0,big=0;for(auto &s:signatures){std::sort(s.begin(),s.end());s.erase(std::unique(s.begin(),s.end()),s.end());assert(s.size());write(s.size());for(auto v:s)write(v);total+=s.size();big=std::max(big,s.size());}
 std::cout<<signatures.size()<<" pools "<<total<<" signatures max pool "<<big<<"\n";
}
