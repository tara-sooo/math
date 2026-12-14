#include <bits/stdc++.h>
using namespace std;
// exact sign of a*x+y, a^4=(25+10sqrt(5))/16, a>0. x,y small integers.
int sign(int x,int y){if(!x)return (y>0)-(y<0);if(!y)return (x>0)-(x<0);if((x>0)==(y>0))return x>0?1:-1; long long X=abs(x),Y=abs(y); long long q=16*Y*Y*Y*Y-25*X*X*X*X; int c=q<=0?-1:((q*q>500*X*X*X*X*X*X*X*X)?1:-1);return x>0?-c:c;}
int sg[19][19];
struct E {int a,b,row;};
vector<E> es; vector<int> labelv,flatvs,tipvs; int degrow[9],vcnt[5],n,ng,torus;
int adj[9],p[16],sz[16],vl[16]; int tipmark[16],cap[16],vsquare; vector<int> chis;
long long matches=0,passlength=0,passcircuits=0,configs=0; set<vector<int>> examples; bool needcross=true; bool stop=false; int limit=0; 
struct DSU {int p[16],s[16]; DSU(){for(int i=0;i<16;i++)p[i]=i,s[i]=1;} int find(int x){while(p[x]!=x)x=p[x];return x;} void merge(int a,int b){a=find(a);b=find(b);if(a!=b){p[b]=a;s[a]+=s[b];}}};
struct Pair{int a,b,rev;};vector<Pair> pairs;
// For any independent set I, the sum of row weights on I cannot exceed its neighbors'.
// Equality requires all edges meeting N to join I, since all interval lengths positive.
bool lenok(){int N[512]={};for(int M=1;M<512;M++){int z=__builtin_ctz((unsigned)M);N[M]=N[M&(M-1)]|adj[z];if(N[M]&M)continue;int D=N[M];int x=__builtin_popcount((unsigned)(D&15))-__builtin_popcount((unsigned)(M&15));int y=__builtin_popcount((unsigned)(D>>4))-__builtin_popcount((unsigned)(M>>4));int s=sg[x+9][y+9];if(s<0)return false;if(!s){for(int k=0;k<9;k++)if((D>>k&1)&&(adj[k]&~M))return false;}}return true;}
bool compat(int i,int j){int r=es[i].row,s=es[j].row;if(r<4&&degrow[r]==1)return s<4&&degrow[s]==1;if(s<4&&degrow[s]==1)return r<4&&degrow[r]==1;if(r>=4&&degrow[r]==1&&s>=4&&degrow[s]>1)return false;if(s>=4&&degrow[s]==1&&r>=4&&degrow[r]>1)return false;return true;}
void rec(int M,DSU d,bool cross){if(!M){++matches;if(needcross&&!cross)return;for(int i=0;i<n;i++)if(d.s[d.find(i)]!=vcnt[labelv[i]])return;++passcircuits;for(int i=0;i<9;i++)adj[i]=0;for(auto q:pairs){int r=es[q.a].row,s=es[q.b].row;adj[r]|=1<<s;adj[s]|=1<<r;}if(!lenok())return;++passlength;if((int)examples.size()<limit){vector<int> ex; for(int i=0;i<9;i++)ex.push_back(degrow[i]-1);ex.insert(ex.end(),labelv.begin(),labelv.end());for(auto q:pairs){ex.push_back(q.a);ex.push_back(q.b);ex.push_back(q.rev);}examples.insert(ex);}return;}
 int best=-1,bcount=1000;for(int i=0;i<n;i++)if(M>>i&1){int cnt=0;for(int j=0;j<n;j++)if(j!=i&&(M>>j&1)&&compat(i,j)){auto a=es[i],b=es[j];cnt+=(labelv[a.a]==labelv[b.a]&&labelv[a.b]==labelv[b.b]);cnt+=(labelv[a.a]==labelv[b.b]&&labelv[a.b]==labelv[b.a]);}if(cnt<bcount){best=i;bcount=cnt;if(cnt==0)return;if(cnt==1)break;}}
 int i=best;auto a=es[i];for(int j=0;j<n;j++)if(j!=i&&(M>>j&1)&&compat(i,j)){auto b=es[j];for(int rv=0;rv<2;rv++){int u=rv?b.b:b.a,v=rv?b.a:b.b;if(labelv[a.a]!=labelv[u]||labelv[a.b]!=labelv[v])continue;DSU t=d;t.merge(a.a,u);t.merge(a.b,v);pairs.push_back({i,j,rv});rec(M^(1<<i)^(1<<j),t,cross||((a.row<4)!=(b.row<4)));pairs.pop_back();}}
}
bool rootcap(int lo,int hi,int capid,int maxTips,vector<int>&budget){int m=hi-lo;for(int mask=1;mask<(1<<m);mask++){if(__builtin_popcount((unsigned)mask)<2)continue;vector<int> used(ng);bool ok=true;for(int i=0;i<m;i++)if(mask>>i&1){if(++used[labelv[lo+i]]>budget[labelv[lo+i]]){ok=false;break;}}if(!ok)continue;for(int i=0;i<m&&ok;i++)if(mask>>i&1){int j=i,t=tipmark[lo+i];do{j=(j+1)%m;t+=tipmark[lo+j];}while(!(mask>>j&1));if(t>maxTips)ok=false;}if(ok)return true;}return false;}
bool rootok(){vector<int> a(ng),b(ng),w(ng),pS(ng),pT(ng);for(int i=0;i<n;i++){if(tipmark[i]){if(cap[i]==0)a[labelv[i]]++;else b[labelv[i]]++;}else w[labelv[i]]++;}for(int t=0;t<ng;t++){if(torus>=0&&t!=torus)continue;bool ok=true;for(int j=0;j<ng;j++){int d=5*a[j]-4*b[j];if(d%10){ok=false;break;}d/=10;int r=a[j]+b[j]+w[j]-2*(j==t?-1:1);if((r-d)%2||r-d<0||r+d<0){ok=false;break;}pS[j]=(r-d)/2;pT[j]=(r+d)/2;}if(ok&&rootcap(0,vsquare,0,2,pS)&&rootcap(vsquare,n,1,3,pT))return true;}return false;}
void labels(int i,vector<int>&rem){if(i==(int)flatvs.size()){++configs;if(!rootok())return;fill(vcnt,vcnt+5,0);for(int v:labelv)vcnt[v]++;rec((1<<n)-1,DSU(),false);return;}for(int j=0;j<ng;j++)if(rem[j]){labelv[flatvs[i]]=j;rem[j]--;labels(i+1,rem);rem[j]++;}}
vector<vector<int>> comps(int w,int m){if(m==1)return {{w}};vector<vector<int>>v;for(int j=0;j<=w;j++)for(auto a:comps(w-j,m-1)){a.insert(a.begin(),j);v.push_back(a);}return v;}
vector<int> tr,pr;void setup(vector<int> a,vector<int> b,vector<int> tip,vector<int> w){es.clear();labelv.clear();flatvs.clear();int v=0;for(int r=0;r<9;r++){int c=r<4?a[r]:b[r-4];degrow[r]=c+1;int start=v;labelv.push_back(tip[r]);tipmark[v]=1;cap[v]=r>=4;v++;for(int j=0;j<c;j++){flatvs.push_back(v);labelv.push_back(-1);tipmark[v]=0;cap[v]=r>=4;v++;}int next=(r==3?0:r==8?4+accumulate(a.begin(),a.end(),0):v);for(int j=start;j<v;j++)es.push_back({j,j+1<v?j+1:next,r});}n=v;vsquare=4+accumulate(a.begin(),a.end(),0);labels(0,w);}
void solve(string name,vector<int> tip,vector<int> w,bool cx){matches=passlength=passcircuits=configs=0;examples.clear();ng=w.size();torus=(name=="A"||name=="B"||name=="D"||name=="F")?ng-1:-1;needcross=cx;int W=accumulate(w.begin(),w.end(),0);for(int j=0;j<=W;j++)for(auto a:comps(j,4))for(auto b:comps(W-j,5)){
 // pent tips all same label so rotate pent composition canonical. square rotation only if labels invariant.
 bool can=true;for(int k=1;k<5;k++){auto t=b;rotate(t.begin(),t.begin()+k,t.end());if(t<b){can=false;break;}}if(!can)continue;
 for(int k=1;k<4;k++){bool same=true;for(int i=0;i<4;i++)if(tip[i]!=tip[(i+k)%4])same=false;if(same){auto t=a;rotate(t.begin(),t.begin()+k,t.end());if(t<a)can=false;}}if(!can)continue;setup(a,b,tip,w);}
 cout<<name<<" W="<<W<<" configs="<<configs<<" circuits="<<passcircuits<<" length="<<passlength<<" raw="<<matches<<endl;for(auto ex:examples){cout<<"EX";for(int i:ex)cout<<" "<<i;cout<<endl;}}
int main(int argc,char**argv){for(int x=-9;x<=9;x++)for(int y=-9;y<=9;y++)sg[x+9][y+9]=sign(x,y);string m=argc>1?argv[1]:"all";
 if(m=="all"||m=="A"){solve("A",{0,0,0,0,0,0,0,0,0},{1,2},1);}
 if(m=="all"||m=="B"){for(auto tip:vector<vector<int>>{{0,0,1,1,0,0,0,0,0},{0,1,0,1,0,0,0,0,0}}){for(auto w:vector<vector<int>>{{0,3,2},{2,1,2},{0,1,4}})solve("B",tip,w,1);}}
 if(m=="all"||m=="C"){for(auto tip:vector<vector<int>>{{0,0,1,1,0,0,0,0,0},{0,1,0,1,0,0,0,0,0}}){for(auto w:vector<vector<int>>{{0,3},{2,1}})solve("C",tip,w,1);}}
 if(m=="all"||m=="D"){for(auto w:vector<vector<int>>{{0,3,2},{2,1,2},{0,1,4}})solve("D",{0,0,0,0,1,1,1,1,1},w,1);}
 if(m=="all"||m=="E"){for(auto w:vector<vector<int>>{{0,3},{2,1}})solve("E",{0,0,0,0,1,1,1,1,1},w,0);}
 if(m=="all"||m=="F"||m=="G"){for(auto tip:vector<vector<int>>{{0,0,1,1,2,2,2,2,2},{0,1,0,1,2,2,2,2,2}}){if(m=="all"||m=="F")for(auto w:vector<vector<int>>{{3,1,1,2},{1,3,1,2},{1,1,3,2},{1,1,1,4}})solve("F",tip,w,1);if(m=="all"||m=="G")for(auto w:vector<vector<int>>{{3,1,1},{1,3,1},{1,1,3}})solve("G",tip,w,1);}}
}
