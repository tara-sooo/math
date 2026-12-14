#include <bits/stdc++.h>
using namespace std;
using Layout=vector<string>;
const int Llo=1906,Lhi=1907,Dhi=2247;
vector<Layout> caplayouts(string tips,string flats){
 set<Layout> ss;int n=tips.size();sort(tips.begin(),tips.end());sort(flats.begin(),flats.end());
 do{
   bool ok=true;for(int i=1;i<n;i++)if(tips.substr(i)+tips.substr(0,i)<tips){ok=false;break;}if(!ok)continue;
   vector<string> fs;do{fs.push_back(flats);}while(next_permutation(flats.begin(),flats.end()));
   for(auto f:fs){Layout L(n);function<void(int,int)> rec=[&](int k,int j){
     if(k==n){if(j!=(int)f.size())return;for(int z=1;z<n;z++){
       Layout q;for(int a=0;a<n;a++)q.push_back(L[(a+z)%n]);
       string t;for(auto &s:q)t+=s[0];if(t==tips&&q<L)return;}
       ss.insert(L);return;}
     for(int z=0;z<=(int)f.size()-j;z++){L[k]=tips.substr(k,1)+f.substr(j,z);rec(k+1,j+z);}
   };rec(0,0);}
 }while(next_permutation(tips.begin(),tips.end()));
 return vector<Layout>(ss.begin(),ss.end());
}
int sgn(int x,int y){int lo=min(Llo*x,Lhi*x)+1000*y,hi=max(Llo*x,Lhi*x)+1000*y;if(lo>0)return 1;if(hi<0)return -1;assert(x==0&&y==0);return 0;}
struct E{int a,b,rev;};
struct Stats{uint64_t layouts=0,match=0,length=0,circuit=0,phys=0,core=0,cross=0;};
struct Enum{
 string groups="XYZAB";array<int,128>p{},chi{},ng[2]{};Stats stat;
 vector<int>lab,cap,row,tip,nxt,prev,whole,fc,forced;vector<vector<E>>ad;vector<E>out;
 int N,targetW=-1;bool single[128]{},ann[128]{},hascross=false,dump=false;
 Enum(){p['X']=p['Y']=0;p['Z']=4;p['A']=p['B']=1;chi['X']=chi['Y']=chi['Z']=1;}
 bool roots(Layout &L){
  vector<int>a,t;for(auto s:L)for(int j=0;j<(int)s.size();j++){a.push_back(s[j]);t.push_back(j==0);}
  int k=a.size();for(int mask=1;mask<(1<<k);mask++){
    if(__builtin_popcount((unsigned)mask)<2)continue;int cnt[128]={};bool ok=true;
    for(int i=0;i<k;i++)if(mask>>i&1&&++cnt[a[i]]>p[a[i]]){ok=false;break;}if(!ok)continue;
    for(int i=0;i<k;i++)if(mask>>i&1){int j=(i+1)%k,r=t[i]+t[j];while(!(mask>>j&1)){j=(j+1)%k;r+=t[j];}if(r>2){ok=false;break;}}
    if(ok)return true;
  }return false;
 }
 bool lenok(){
  int nb[11]={};for(auto e:out){int i=row[e.a],j=row[e.b];nb[i]|=1<<j;nb[j]|=1<<i;}
  int seen=0,mask=15;for(int i=0;i<11;i++)if(!(seen>>i&1)){
   int co=1<<i,fr=co;while(fr){int j=__builtin_ctz(fr);fr&=fr-1;int a=nb[j]&~co;fr|=a;co|=a;}seen|=co;
   for(int s=co;s;s=(s-1)&co){int ns=0;for(int z=s;z;z&=z-1)ns|=nb[__builtin_ctz(z)];if(s&ns)continue;
     int a=__builtin_popcount(ns&mask)-__builtin_popcount(s&mask),b=__builtin_popcount(ns&~mask)-__builtin_popcount(s&~mask);int r=sgn(a,b);if(r<0)return false;
     if(r==0){for(int z=ns;z;z&=z-1)if(nb[__builtin_ctz(z)]&~s)return false;}
   }
  }return true;
 }
 bool circuitok(){
  int par[20];iota(par,par+N,0);auto f=[&](int i){while(par[i]!=i)i=par[i];return i;};auto u=[&](int a,int b){par[f(a)]=f(b);};
  for(auto e:out){if(e.rev){u(e.a,nxt[e.b]);u(nxt[e.a],e.b);}else{u(e.a,e.b);u(nxt[e.a],nxt[e.b]);}}
  int ang[20]={};for(int i=0;i<N;i++){int a=tip[i]?(cap[i]?10:7):14;ang[f(i)]+=cap[i]?-a:a;}
  vector<int> ag[128];int cm[128]={};for(int i=0;i<N;i++)if(par[i]==i){ag[lab[i]].push_back((ang[i]%28+28)%28);cm[lab[i]]|=1<<cap[i];}
  bool bridge=false;
  for(auto x:groups){auto &a=ag[x];if(chi[x]){if(a.size()!=1||a[0]!=0)return false;}else if(ann[x]){if(a.size()!=2||!(a[0]==a[1]||a[0]==(28-a[1])%28))return false;if(cm[x]==3)bridge=true;}else if(a.size()!=1||a[0]!=0)return false;}
  return hascross||bridge;
 }
 bool physical(){
  int ne=out.size(),lo[10]={},hi[10]={},idx[20]={},co[11][10]={};
  for(int e=0;e<ne;e++){auto a=out[e];idx[a.a]=idx[a.b]=e;co[row[a.a]][e]++;co[row[a.b]][e]++;hi[e]=(cap[a.a]||cap[a.b])?1000:Lhi;}
  auto floorq=[](int a,int b){return a>=0?a/b:-((-a+b-1)/b);};auto ceilq=[&](int a,int b){return -floorq(-a,b);};
  for(int it=0;it<100;it++){bool ch=false;for(int i=0;i<11;i++){
    int a=i<4?Llo:1000,b=i<4?Lhi:1000,ls=0,hs=0;for(int e=0;e<ne;e++){ls+=co[i][e]*lo[e];hs+=co[i][e]*hi[e];}if(ls>b||hs<a)return false;
    for(int e=0;e<ne;e++)if(co[i][e]){int c=co[i][e],otherl=0,otherh=0;for(int f=0;f<ne;f++)if(f!=e){otherl+=co[i][f]*lo[f];otherh+=co[i][f]*hi[f];}
     int l=max(lo[e],floorq(a-otherh,c)),h=min(hi[e],ceilq(b-otherl,c));if(l>h||h<=0)return false;if(l!=lo[e]||h!=hi[e])ch=true;lo[e]=l;hi[e]=h;}
   }if(!ch)break;}
   int S=0;while(S<N&&!cap[S])S++;int xl[20]={},xh[20]={},yl[20]={},yh[20]={};
   for(int i=1;i<S;i++){
    int e=idx[i-1],dx=(row[i-1]==0?1:row[i-1]==2?-1:0),dy=(row[i-1]==1?1:row[i-1]==3?-1:0);
    xl[i]=xl[i-1]+min(dx*lo[e],dx*hi[e]);xh[i]=xh[i-1]+max(dx*lo[e],dx*hi[e]);
    yl[i]=yl[i-1]+min(dy*lo[e],dy*hi[e]);yh[i]=yh[i-1]+max(dy*lo[e],dy*hi[e]);
    if(tip[i]){xl[i]=(row[i]==1||row[i]==2)?Llo:0;xh[i]=(row[i]==1||row[i]==2)?Lhi:0;yl[i]=(row[i]==2||row[i]==3)?Llo:0;yh[i]=(row[i]==2||row[i]==3)?Lhi:0;}
   }
   auto distbad=[&](int i,int j){long long x=max({0,xl[i]-xh[j],xl[j]-xh[i]}),y=max({0,yl[i]-yh[j],yl[j]-yh[i]});return x*x+y*y>1LL*Dhi*Dhi;};
   for(int mask=1;mask<(1<<S);mask++){
    if(__builtin_popcount((unsigned)mask)<2)continue;int cnt[128]={};bool ok=true;for(int i=0;i<S;i++)if(mask>>i&1&&++cnt[lab[i]]>p[lab[i]]){ok=false;break;}if(!ok)continue;
    for(int i=0;i<S;i++)if(mask>>i&1){vector<int>a{i};int j=(i+1)%S;while(!(mask>>j&1)){a.push_back(j);j=(j+1)%S;}a.push_back(j);for(int u:a)for(int v:a)if(distbad(u,v))ok=false;if(!ok)break;}
    if(ok)return true;
   }return false;
 }
 void rec(uint32_t mask,int cross){
  if(!mask){hascross=cross>0;stat.match++;if(!lenok())return;stat.length++;if(!circuitok())return;stat.circuit++;if(!physical())return;stat.phys++;stat.core++;stat.cross+=hascross;
    if(dump){for(int i=0;i<N;i++)cout<<(char)lab[i]<<","<<row[i]<<","<<tip[i]<<" ";cout<<";";for(auto e:out)cout<<e.a<<","<<e.b<<","<<e.rev<<" ";cout<<"\n";}return;}
   int a=-1,best=1000;for(uint32_t z=mask;z;z&=z-1){int i=__builtin_ctz(z),n=0;for(auto e:ad[i])if(mask>>e.b&1)n++;if(n<best){a=i;best=n;if(n==0)return;if(n==1)break;}}
   for(auto e:ad[a])if(mask>>e.b&1){out.push_back(e);rec(mask^(1u<<a)^(1u<<e.b),cross+(cap[a]!=cap[e.b]));out.pop_back();}
 }
 void onlayout(Layout &L,Layout &O){
  lab.clear();cap.clear();row.clear();tip.clear();nxt.clear();prev.clear();whole.clear();fc.clear();forced.clear();
  for(int i=0;i<128;i++)ng[0][i]=ng[1][i]=0;
  for(int c=0;c<2;c++){auto &T=c?O:L;int base=lab.size();for(int j=0;j<(int)T.size();j++){auto s=T[j];for(int k=0;k<(int)s.size();k++){lab.push_back(s[k]);cap.push_back(c);row.push_back(j+(c?4:0));tip.push_back(k==0);whole.push_back(s.size()==1);nxt.push_back(lab.size());prev.push_back((int)lab.size()-2);ng[c][(int)s[k]]++;}}nxt.back()=base;prev[base]=lab.size()-1;}
  N=lab.size();fc.resize(N);forced.assign(N,-1);
  for(int i=0;i<N;i++){
    int a=lab[i],b=lab[nxt[i]],c=cap[i];fc[i]=(chi[a]&&ng[c][a]==1&&ng[1-c][a]>0)||(chi[b]&&ng[c][b]==1&&ng[1-c][b]>0);
    if(single[a]){if(forced[i]!=-1&&forced[i]!=prev[i])return;forced[i]=prev[i];}
    if(single[b]){if(forced[i]!=-1&&forced[i]!=nxt[i])return;forced[i]=nxt[i];}
  }
  ad.assign(N,{});
  for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
    bool cr=cap[i]!=cap[j];if(!cr&&(fc[i]||fc[j]))continue;
    if(cap[i]==1&&cap[j]==1&&whole[i]!=whole[j])continue;
    if((cap[i]==0&&whole[i])||(cap[j]==0&&whole[j]))if(cap[i]||cap[j]||!whole[i]||!whole[j])continue;
    if((forced[i]!=-1&&forced[i]!=j)||(forced[j]!=-1&&forced[j]!=i))continue;
    for(int rev=0;rev<2;rev++){
      if((forced[i]!=-1||forced[j]!=-1)&&!rev)continue;
      if(lab[i]!=(rev?lab[nxt[j]]:lab[j])||lab[nxt[i]]!=(rev?lab[j]:lab[nxt[j]]))continue;
      if(forced[i]!=-1){bool ok=(single[lab[i]]&&(i==(rev?nxt[j]:j)))||(single[lab[nxt[i]]]&&(nxt[i]==(rev?j:nxt[j])));if(!ok)continue;}
      if(forced[j]!=-1){bool ok=(single[lab[j]]&&(j==(rev?nxt[i]:i)))||(single[lab[nxt[j]]]&&(nxt[j]==(rev?i:nxt[i])));if(!ok)continue;}
      ad[i].push_back({i,j,rev});ad[j].push_back({j,i,rev});
    }
  }
  for(auto &a:ad)if(a.empty())return;stat.layouts++;rec((1u<<N)-1,0);
 }
 void run(){
  int w[]={1,1,1,2,2};
  for(int am=3;am>=0;am--){ann['A']=single['A']=am&1;ann['B']=single['B']=am&2;
    function<void(int,string,string)> alloc=[&](int i,string a,string b){if(i==5){
      if(targetW!=-1&&(int)a.size()!=targetW)return;
      auto L=caplayouts("XXYY",a);auto O=caplayouts("ZZZZZZZ",b);
      for(auto &l:L)if(roots(l))for(auto &o:O)onlayout(l,o);return;}
      for(int j=0;j<=w[i];j++)alloc(i+1,a+string(j,groups[i]),b+string(w[i]-j,groups[i]));};alloc(0,"","");
  }
 }
};
int main(int argc,char**argv){Enum e;if(argc>1)e.targetW=stoi(argv[1]);if(argc>2)e.dump=true;e.run();auto s=e.stat;cerr<<"7D-7-11122 "<<s.layouts<<" "<<s.match<<" "<<s.length<<" "<<s.circuit<<" "<<s.phys<<" "<<s.core<<" cross="<<s.cross<<endl;}
