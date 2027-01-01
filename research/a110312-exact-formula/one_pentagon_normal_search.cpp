// Normal-coordinate construction search for the exact three preserving exterior records.
// Exact combinatorial/affine necessary-condition scan; no geometric realization is presumed.
#include <algorithm>
#include <array>
#include <vector>
#include <set>
#include <iostream>
#include <functional>
#include <numeric>
#include <cstdlib>
using namespace std;
constexpr int NR=10, NF=6, MAXN=200, pp=113;
struct S{int v,r,e,g;};struct Rec{int s,t,e,k,y;};
Rec R[NR];vector<S> F[NF];int N[NR],O[NR],sl[MAXN],TOT;
int U,II;
int md(int x,int p=pp){x%=p;return x<0?x+p:x;}
int powp(int x,int k){int g=1;x=md(x);for(k=md(k,pp-1);k;k/=2){if(k%2)g=g*x%pp;x=x*x%pp;}return g;}
int dp(const int* a,const int* b,const int* c){return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]);}
struct UF{
 array<unsigned char,MAXN> p{},s{};int n,loops=0;
 UF(int nn):n(nn){for(int i=0;i<nn;i++)p[i]=i,s[i]=1;}
 int find(int i){while(p[i]!=i){p[i]=p[p[i]];i=p[i];}return i;}
 void link(int i,int j){i=find(i);j=find(j);if(i==j){loops++;return;}if(s[i]<s[j])swap(i,j);p[j]=i;s[i]+=s[j];n--;}
};
using XY=pair<int,int>;using Pat=vector<XY>;
using Ls=vector<Pat>;
int slot(S a,int pos){return O[a.r]+(a.g>0?pos:N[a.r]-1-pos);}
Ls choose(int j){
 auto f=F[j];int m=f.size();
 if(m==2){if(N[f[0].r]!=N[f[1].r])return {};Pat p;int n=N[f[0].r];for(int k=0;k<n;k++)p.emplace_back(slot(f[0],k),slot(f[1],n-1-k));return {p};}
 int n[4];for(int i=0;i<4;i++)n[i]=N[f[i].r];
 int z=n[0]+n[2]-n[1]-n[3];if(abs(z)%4!=2)return {};int off=z>0?0:1;
 int nn[4];for(int i=0;i<4;i++)nn[i]=n[(off+i)%4];
 int d=abs(z)/2;Ls ans;
 for(int a=0;a<=min(nn[3],nn[0]-d);a++){
  int l[4];l[0]=a;l[1]=nn[0]-a-d;l[2]=nn[1]-l[1];l[3]=nn[3]-a;
  if(*min_element(l,l+4)<0||l[2]+l[3]+d!=nn[2])continue;
  if((l[0]%2^(f[off].v>=10))!=(l[3]%2^(f[(off+3)%4].v>=10)))continue;
  if((l[1]%2^(f[(off+1)%4].v>=10))!=(l[2]%2^(f[(off+2)%4].v>=10)))continue;
  int X[4][4]={};X[0][2]=X[2][0]=d;
  for(int i=0;i<4;i++)X[i][(i+3)%4]=X[(i+3)%4][i]=l[i];
  int st[4][4];for(int i=0;i<4;i++){int s0=0;for(int h=3;h;h--){int k=(i+h)%4;st[i][k]=s0;s0+=X[i][k];}if(s0!=nn[i])abort();}
  Pat p;
  for(int i=0;i<4;i++)for(int k=i+1;k<4;k++)for(int h=0;h<X[i][k];h++)
   p.emplace_back(slot(f[(i+off)%4],st[i][k]+h),slot(f[(k+off)%4],st[k][i]+X[i][k]-1-h));
  ans.push_back(p);
 }return ans;
}
long long weights=0,planar=0,multicurves=0,proper=0,aphase=0,amod=0,affine=0;
bool trans(int A[3],const array<int,MAXN>&c){
 int h[10][4]={};
 for(int j=0;j<10;j++){
  for(int k=0;k<N[j];k++){
   int w=c[O[j]+k],d=(!R[j].s)^(k%2);int a0=powp(A[w],d?1:-1);
   for(int i=0;i<3;i++)h[j][i]=h[j][i]*a0%pp;
   h[j][w]=md(h[j][w]+(d?1:-a0));
  }h[j][3]=R[j].y;
 }
 int rr=0;
 for(int i=0;i<3;i++){int k=rr;while(k<10&&!h[k][i])k++;if(k==10)continue;
  for(int u=0;u<4;u++)swap(h[rr][u],h[k][u]);int inv=powp(h[rr][i],-1);
  for(k=rr+1;k<10;k++)if(h[k][i]){int t=h[k][i]*inv%pp;for(int u=i;u<4;u++)h[k][u]=md(h[k][u]-t*h[rr][u]);}rr++;}
 for(int j=rr;j<10;j++)if(h[j][3]) return rr<3;return true;
}
void analyze(UF &g){
 if(g.n!=3)return;multicurves++;
 array<int,MAXN> c{};int ids[MAXN];fill(ids,ids+TOT,-1);int rr=0;
 for(int i=0;i<TOT;i++){int y=g.find(i);if(ids[y]<0)ids[y]=rr++;c[i]=ids[y];}
 int M[10][3]={};
 for(int j=0;j<10;j++){
  int s=1-2*R[j].s;for(int k=0;k<N[j];k++,s=-s){
   int a=c[O[j]+k];if(k&&a==c[O[j]+k-1])return;M[j][a]+=s;
  }
 }
 proper++;
 int row[3]={-1,-1,-1},det=0;
 for(int i=0;i<10&&!det;i++)for(int j=0;j<i&&!det;j++)for(int k=0;k<j&&!det;k++)if((det=dp(M[i],M[j],M[k])))row[0]=i,row[1]=j,row[2]=k;
 if(!det)return;int E[3],q[3];
 for(int t=0;t<3;t++){int v[3][3];for(int k=0;k<3;k++)for(int s=0;s<3;s++)v[k][s]=s==t?R[row[k]].e:M[row[k]][s];int h=dp(v[0],v[1],v[2]);if(h%det)return;E[t]=h/det;}
 for(int j=0;j<10;j++)if(M[j][0]*E[0]+M[j][1]*E[1]+M[j][2]*E[2]!=R[j].e)return;
 aphase++;
 for(int a=0;a<64;a++){int b=a;for(int i=0;i<3;i++,b/=4)q[i]=b%4;bool good=true;
  for(int j=0;j<10;j++)if(md(M[j][0]*q[0]+M[j][1]*q[1]+M[j][2]*q[2]-R[j].k,4)){good=false;break;}
  if(!good)continue;amod++;int A[3];for(int i=0;i<3;i++)A[i]=powp(U,E[i])*powp(II,q[i])%pp;
  if(!trans(A,c))continue;affine++;if(affine>300)continue;
  cout<<"candidate T="<<TOT<<" e:";for(auto x:E)cout<<' '<<x;cout<<" k:";for(auto x:q)cout<<' '<<x;cout<<" words:";
  for(int j=0;j<10;j++){cout<<' ';for(int k=0;k<N[j];k++)cout<<c[O[j]+k];}cout<<'\n';
 }
}
void test(){
 weights++;TOT=0;for(int i=0;i<10;i++){O[i]=TOT;TOT+=N[i];}vector<Ls> ps;for(int j=0;j<6;j++){auto h=choose(j);if(h.empty())return;ps.push_back(h);}
 planar++;sort(ps.begin(),ps.end(),[](auto&a,auto&b){return a.size()<b.size();});
 auto rec=[&](auto&&rec,int j,UF uf)->void{
  if(j==6){analyze(uf);return;}
  for(auto&p:ps[j]){
   UF v=uf;for(auto [a,b]:p)v.link(a,b);if(v.loops>3)continue;
   bool bad=false;for(int r=0;r<10&&!bad;r++)for(int k=1;k<N[r];k++)if(v.find(O[r]+k)==v.find(O[r]+k-1)){bad=true;break;}
   if(!bad)rec(rec,j+1,v);
  }
 };rec(rec,0,UF(TOT));
}
int main(int argc,char**argv){
 int nn,mm;cin>>nn>>mm;for(auto&r:R)cin>>r.s>>r.t>>r.e>>r.k;for(auto&f:F){int n;cin>>n;for(int j=0;j<n;j++){S a;cin>>a.v>>a.r>>a.e>>a.g;f.push_back(a);}}
 cin>>II>>U;for(auto&r:R)cin>>r.y;if(!cin)abort();
 vector<vector<int>> cls;int link[10];iota(link,link+10,0);
 for(auto f:F)if(f.size()==2)link[f[1].r]=f[0].r;
 for(int i=0;i<10;i++)if(link[i]==i){vector<int> a;for(int j=0;j<10;j++)if(link[j]==i)a.push_back(j);cls.push_back(a);}
 for(int i=0;i<10;i++)N[i]=1+(R[i].s==R[i].t);
 int minT=accumulate(N,N+10,0),lim=argc>1?atoi(argv[1]):40,lo=argc>2?atoi(argv[2]):0;
 if(lim>MAXN||lim<0||lo<0){cerr<<"unsupported side-count cutoff (0.."<<MAXN<<")\n";return 2;}
 for(int tot=minT;tot<=lim;tot+=2){
  if(tot<lo)continue;
  auto play=[&](auto&&play,int j,int r)->void{
   if(j==(int)cls.size()){if(!r)test();return;}
   auto &c=cls[j];int cost=c.size();
   int base=1+(R[c[0]].s==R[c[0]].t);
   for(int h=0;h*cost<=r;h++){for(int n:c)N[n]=base+2*h;play(play,j+1,r-cost*h);}
  };play(play,0,(tot-minT)/2);
  cout<<"T "<<tot<<" cumulative weights "<<weights<<" planar "<<planar<<" three+proper "<<proper<<" phase "<<aphase<<" tors "<<amod<<" affine113 "<<affine<<"\n"<<flush;
 }
}
