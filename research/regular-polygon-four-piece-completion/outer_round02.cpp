// C++17. Compile with -DSQUARE for (4,7), otherwise (3,8).
// Optional first argument: inventory name prefix; second: number of long-cap flats.
// All geometry filters use outward rational bounds, never floating point.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
#ifdef SQUARE
constexpr bool sq=true;
#else
constexpr bool sq=false;
#endif
constexpr int m=sq?4:3,n=11-m,H=sq?14:12,P=2*H;
constexpr int Llo=sq?1906:3339,Lhi=sq?1907:3340,Dhi=sq?2247:2614;
struct Group{char name; int t,v,w,chi;};
struct Inventory{string name;vector<Group> g;};
vector<Inventory> inventories(){
 vector<Inventory> out;
 auto add=[&](string s,vector<Group> g){out.push_back({s,g});};
 if(sq){
 vector<vector<Group>> tp={{{'X',4,7,0,0}},{{'X',4,0,0,0},{'Y',0,7,0,0}},{{'X',2,7,0,0},{'Y',2,0,0,0}},{{'X',2,0,0,0},{'Y',2,0,0,0},{'Z',0,7,0,0}}};
 for(int W:{1,3,5,7})for(int k=0;k<4;k++){
   int D=(W-1)/2;auto base=tp[k];int n=base.size();if(D>n)continue;
   for(int mask=0;mask<(1<<n);mask++)if(__builtin_popcount((unsigned)mask)==D){
     for(int h=0;h<=W/2;h++){
       auto g=base;for(int i=0;i<n;i++)g[i].chi=mask>>i&1;
       for(int i=0;i<h;i++)g.push_back({char('A'+i),0,0,0,0});
       if(h==0&&D==n)continue;
       function<void(int,int)> rec=[&](int i,int rem){if(i==(int)g.size()){
          if(rem)return;string name=to_string(W)+char('A'+k)+"-"+to_string(mask)+"-";
          for(auto x:g)name+=to_string(x.w);add(name,g);return;}
          int a=i<n?((g[i].t+g[i].v-(g[i].t/2-2*g[i].v/7))&1):2;
          for(int w=a;w<=rem;w+=2){g[i].w=w;rec(i+1,rem-w);}
       };rec(0,W);
     }
   }
 }return out;
 }
 for(int ty=0;ty<2;ty++){
  int x=ty?0:1,y=ty?1:0,tx=ty?4:0,vy=ty?4:8; string a=ty?"5g2M":"5g2P";
  add(a+"X",{{'X',3,tx,x+2,1},{'Y',0,vy,y,1},{'A',0,0,2,0}});
  add(a+"Y",{{'X',3,tx,x,1},{'Y',0,vy,y+2,1},{'A',0,0,2,0}});
  add(a+"A",{{'X',3,tx,x,1},{'Y',0,vy,y,1},{'A',0,0,4,0}});
  add(a+"AA",{{'X',3,tx,x,1},{'Y',0,vy,y,1},{'A',0,0,2,0},{'B',0,0,2,0}});
 }
 for(char nd:string("XYZ"))for(char ex:string("XYZA")){
   vector<Group>g;for(char a:string("XYZ"))g.push_back({a,a=='X'?3:0,a=='X'?0:4,a==ex?3:1,a==nd?0:1});
   if(ex=='A')g.push_back({'A',0,0,2,0});add(string("5g3")+nd+ex,g);
 }
 for(char ex:string("XYZA")){
   vector<Group>g;for(char a:string("XYZ"))g.push_back({a,a=='X'?3:0,a=='X'?0:4,a==ex?3:1,1});
   g.push_back({'A',0,0,ex=='A'?4:2,0});add(string("7")+ex,g);
 }
 add("3X",{{'X',3,4,2,1},{'Y',0,4,1,0}});
 add("3Y",{{'X',3,4,0,1},{'Y',0,4,3,0}});
 return out;
}
using Layout=vector<string>;
vector<Layout> caplayouts(string tips,string flats,int minflat){
 set<Layout> ss;int n=tips.size();sort(tips.begin(),tips.end());sort(flats.begin(),flats.end());
 do{
   bool ok=true;for(int i=1;i<n;i++)if(tips.substr(i)+tips.substr(0,i)<tips){ok=false;break;}if(!ok)continue;
   vector<string> fs;do{fs.push_back(flats);}while(next_permutation(flats.begin(),flats.end()));
   for(auto f:fs){Layout L(n);function<void(int,int)> rec=[&](int k,int j){
     if(k==n){if(j!=(int)f.size())return;for(int z=1;z<n;z++){
       Layout q;for(int a=0;a<n;a++)q.push_back(L[(a+z)%n]);
       string t;for(auto &s:q)t+=s[0];if(t==tips&&q<L)return;}
       ss.insert(L);return;}
     int maxlen=(int)f.size()-j-minflat*(n-k-1);
     for(int z=minflat;z<=maxlen;z++){L[k]=tips.substr(k,1)+f.substr(j,z);rec(k+1,j+z);}
   };rec(0,0);}
 }while(next_permutation(tips.begin(),tips.end()));
 return vector<Layout>(ss.begin(),ss.end());
}
int sgn(int x,int y){int lo=min(Llo*x,Lhi*x)+1000*y,hi=max(Llo*x,Lhi*x)+1000*y;if(lo>0)return 1;if(hi<0)return -1;assert(x==0&&y==0);return 0;}
struct E{int a,b,rev;};
struct Stats{uint64_t layouts=0,match=0,length=0,circuit=0,phys=0,core=0;};
struct Enum{
 vector<Group>g;int nd;array<int,128>p{},chi{},ng[2]{};Stats stat;
 vector<int>lab,cap,row,tip,nxt,prev,whole,fc,forced;vector<vector<E>>ad;vector<E>out;
 int N,coreangle=0,targetW=-1;bool single[128]{},ann[128]{},hascross=false,dump=false;
 Enum(vector<Group>gg):g(gg){nd=0;for(auto x:g){nd+=x.chi==0;int d=2*x.t/m-2*x.v/n;p[x.name]=(x.t+x.v+x.w-d)/2-x.chi;chi[x.name]=x.chi;}}
 bool roots(Layout &L){
  if(!sq){map<int,int> c;function<bool(int)> f=[&](int i){if(i==3)return true;for(int j=1;j<(int)L[i].size();j++){char a=L[i][j];if(c[a]<p[a]){c[a]++;if(f(i+1))return true;c[a]--;}}return false;};return f(0);}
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
  int seen=0,mask=(1<<m)-1;for(int i=0;i<11;i++)if(!(seen>>i&1)){
   int co=1<<i,fr=co;while(fr){int j=__builtin_ctz(fr);fr&=fr-1;int a=nb[j]&~co;fr|=a;co|=a;}seen|=co;
   for(int s=co;s;s=(s-1)&co){int ns=0;for(int z=s;z;z&=z-1)ns|=nb[__builtin_ctz(z)];if(s&ns)continue;
     int a=__builtin_popcount(ns&mask)-__builtin_popcount(s&mask),b=__builtin_popcount(ns&~mask)-__builtin_popcount(s&~mask);int r=sgn(a,b);if(r<0)return false;
     if(r==0){for(int z=ns;z;z&=z-1)if(nb[__builtin_ctz(z)]&~s)return false;}
   }
  }return true;
 }
 bool circuitok(){
  coreangle=0;int par[20];iota(par,par+N,0);auto f=[&](int i){while(par[i]!=i)i=par[i];return i;};auto u=[&](int a,int b){par[f(a)]=f(b);};
  for(auto e:out){if(e.rev){u(e.a,nxt[e.b]);u(nxt[e.a],e.b);}else{u(e.a,e.b);u(nxt[e.a],nxt[e.b]);}}
  int ang[20]={};for(int i=0;i<N;i++){int a=tip[i]?(cap[i]?H-2*H/n:H-2*H/m):H;ang[f(i)]+=cap[i]?-a:a;}
  vector<int> ag[128];int cm[128]={};for(int i=0;i<N;i++)if(par[i]==i){ag[lab[i]].push_back((ang[i]%P+P)%P);cm[lab[i]]|=1<<cap[i];}
  bool bridge=false;
  for(auto x:g){auto &a=ag[x.name];if(x.chi){if(a.size()!=1||a[0]!=0)return false;}else if(ann[x.name]){if(a.size()!=2||!(a[0]==a[1]||a[0]==(P-a[1])%P))return false;if(nd==1)coreangle=a[0];if(cm[x.name]==3)bridge=true;}else if(a.size()!=1||a[0]!=0)return false;}
  return hascross||bridge;
 }
 bool physical(){
  int ne=out.size(),lo[10]={},hi[10]={},idx[20]={},co[11][10]={};
  for(int e=0;e<ne;e++){auto a=out[e];idx[a.a]=idx[a.b]=e;co[row[a.a]][e]++;co[row[a.b]][e]++;hi[e]=(cap[a.a]||cap[a.b])?1000:(sq?Lhi:Dhi);}
  auto floorq=[](int a,int b){return a>=0?a/b:-((-a+b-1)/b);};auto ceilq=[&](int a,int b){return -floorq(-a,b);};
  for(int it=0;it<100;it++){bool ch=false;for(int i=0;i<11;i++){
    int a=i<m?Llo:1000,b=i<m?Lhi:1000,ls=0,hs=0;for(int e=0;e<ne;e++){ls+=co[i][e]*lo[e];hs+=co[i][e]*hi[e];}if(ls>b||hs<a)return false;
    for(int e=0;e<ne;e++)if(co[i][e]){int c=co[i][e],otherl=0,otherh=0;for(int f=0;f<ne;f++)if(f!=e){otherl+=co[i][f]*lo[f];otherh+=co[i][f]*hi[f];}
     int l=max(lo[e],floorq(a-otherh,c)),h=min(hi[e],ceilq(b-otherl,c));if(l>h||h<=0)return false;if(l!=lo[e]||h!=hi[e])ch=true;lo[e]=l;hi[e]=h;}
   }if(!ch)break;}
  if(sq){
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
  vector<int>flat;vector<int> rows[3];for(int z=0;z<N;z++)if(cap[z]==0){rows[row[z]].push_back(z);if(!tip[z])flat.push_back(z);}
  auto reach=[&](int r,int a,int b){int l=0,h=0;for(int j=0;j<(int)rows[r].size();j++){
    int e=idx[rows[r][j]];if(a<=j&&j<b)l+=lo[e];else h+=hi[e];}return max(l,Llo-h);};
  for(int mask=0;mask<(1<<(int)flat.size());mask++){
   int cnt[128]={};bool root[20]={};bool ok=true;for(int j=0;j<(int)flat.size();j++)if(mask>>j&1){int z=flat[j];root[z]=true;if(++cnt[lab[z]]>p[lab[z]]){ok=false;break;}}if(!ok)continue;
   int first[3],last[3];for(int i=0;i<3;i++){
    int st=0;first[i]=-1;int sz=rows[i].size();for(int j=1;j<sz;j++)if(root[rows[i][j]]){if(first[i]<0)first[i]=reach(i,0,j);if(reach(i,st,j)>Dhi){ok=false;break;}st=j;}
    if(!ok||first[i]<0){ok=false;break;}last[i]=reach(i,st,sz);if(last[i]>Dhi){ok=false;break;}
   }if(!ok)continue;
   int need=0;for(int i=0;i<3;i++)if(first[i]>=2264&&last[(i+2)%3]>=2264)need++;
   if(need>1||cnt['X']+need>p['X'])continue;
   return true;
  }return false;
 }
 struct O{int s,r;};
 static O mul(O a,O b){return {a.s*b.s,(a.r+a.s*b.r)%P};}
 static O inv(O a){return {a.s,-a.s*a.r};}
 O motion(E e){int a=e.a,b=e.b,sa=e.rev?1:-1;auto angle=[&](int z){return cap[z]?-(P/n)*(row[z]-m):(P/m)*row[z];};return {sa,angle(b)+(sa==1?H:0)-sa*angle(a)};}
 bool coreok(){
   if(!hascross||nd!=1||coreangle==0)return true;
   O base{1,0};bool found=false;
   for(auto e:out)if(cap[e.a]!=cap[e.b]){base=motion(e);if(cap[e.a])base=inv(base);found=true;break;}assert(found);
   int gcdT=P,ref=-1000;bool refl=false;
   for(auto e:out){O a=motion(e);if(cap[e.a]!=cap[e.b]){if(cap[e.a])a=inv(a);a=mul(inv(base),a);}else if(cap[e.a])a=mul(mul(inv(base),a),base);
     if(a.s==1)gcdT=std::gcd(gcdT,abs(a.r));else if(!refl){ref=a.r;refl=true;}else gcdT=std::gcd(gcdT,abs(a.r-ref));}
   return coreangle%std::gcd(P,2*gcdT)==0;
 }
 void rec(uint32_t mask,int cross){
  if(!mask){if(!sq&&!cross)return;hascross=cross>0;stat.match++;if(!lenok())return;stat.length++;if(!circuitok())return;stat.circuit++;if(!physical())return;stat.phys++;if(!coreok())return;stat.core++;
    if(dump){for(int i=0;i<N;i++)cout<<(char)lab[i]<<","<<row[i]<<","<<tip[i]<<" ";cout<<";";for(auto e:out)cout<<e.a<<","<<e.b<<","<<e.rev<<" ";cout<<"\n";}return;}
   int a=-1,best=1000;for(uint32_t z=mask;z;z&=z-1){int i=__builtin_ctz(z),n=0;for(auto e:ad[i])if(mask>>e.b&1)n++;if(n<best){a=i;best=n;if(n==0)return;if(n==1)break;}}
   for(auto e:ad[a])if(mask>>e.b&1){out.push_back(e);rec(mask^(1u<<a)^(1u<<e.b),cross+(cap[a]!=cap[e.b]));out.pop_back();}
 }
 void onlayout(Layout &L,Layout &O){
  lab.clear();cap.clear();row.clear();tip.clear();nxt.clear();prev.clear();whole.clear();fc.clear();forced.clear();
  for(int i=0;i<128;i++)ng[0][i]=ng[1][i]=0;
  for(int c=0;c<2;c++){auto &T=c?O:L;int base=lab.size();for(int j=0;j<(int)T.size();j++){auto s=T[j];for(int k=0;k<(int)s.size();k++){lab.push_back(s[k]);cap.push_back(c);row.push_back(j+(c?m:0));tip.push_back(k==0);whole.push_back(s.size()==1);nxt.push_back(lab.size());prev.push_back((int)lab.size()-2);ng[c][(int)s[k]]++;}}nxt.back()=base;prev[base]=lab.size()-1;}
  N=lab.size();fc.resize(N);forced.assign(N,-1);
  for(int i=0;i<N;i++){
    int a=lab[i],b=lab[nxt[i]],c=cap[i];fc[i]=(chi[a]&&ng[c][a]==1&&ng[1-c][a]>0)||(chi[b]&&ng[c][b]==1&&ng[1-c][b]>0);
    if(single[a]){if(forced[i]!=-1&&forced[i]!=prev[i])return;forced[i]=prev[i];}
    if(single[b]){if(forced[i]!=-1&&forced[i]!=nxt[i])return;forced[i]=nxt[i];}
  }
  ad.assign(N,{});bool crossok=false;
  for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
    bool cr=cap[i]!=cap[j];if(!cr&&(fc[i]||fc[j]))continue;
    if(cap[i]==1&&cap[j]==1&&whole[i]!=whole[j])continue;
    if(sq&&((cap[i]==0&&whole[i])||(cap[j]==0&&whole[j])))if(cap[i]||cap[j]||!whole[i]||!whole[j])continue;
    if((forced[i]!=-1&&forced[i]!=j)||(forced[j]!=-1&&forced[j]!=i))continue;
    for(int rev=0;rev<2;rev++){
      if((forced[i]!=-1||forced[j]!=-1)&&!rev)continue;
      if(lab[i]!=(rev?lab[nxt[j]]:lab[j])||lab[nxt[i]]!=(rev?lab[j]:lab[nxt[j]]))continue;
      if(forced[i]!=-1){bool ok=(single[lab[i]]&&(i==(rev?nxt[j]:j)))||(single[lab[nxt[i]]]&&(nxt[i]==(rev?j:nxt[j])));if(!ok)continue;}
      if(forced[j]!=-1){bool ok=(single[lab[j]]&&(j==(rev?nxt[i]:i)))||(single[lab[nxt[j]]]&&(nxt[j]==(rev?i:nxt[i])));if(!ok)continue;}
      ad[i].push_back({i,j,rev});ad[j].push_back({j,i,rev});if(cr)crossok=true;
    }
  }
  if(!sq&&!crossok)return;for(auto &a:ad)if(a.empty())return;stat.layouts++;rec((1u<<N)-1,0);
 }
 void run(){
  string tips[2];for(auto a:g){tips[0]+=string(a.t,a.name);tips[1]+=string(a.v,a.name);}int ndmask=0;for(int i=0;i<(int)g.size();i++)if(g[i].chi==0)ndmask|=1<<i;
  for(int am=ndmask;;am=(am-1)&ndmask){if(nd!=1||am==ndmask){for(int i=0;i<(int)g.size();i++){auto a=g[i];ann[a.name]=(am>>i&1);single[a.name]=ann[a.name]&&a.t+a.v+a.w==2;}
    function<void(int,string,string)> alloc=[&](int i,string a,string b){if(i==(int)g.size()){
      if((!sq&&a.size()<3)||(targetW!=-1&&(int)a.size()!=targetW))return;
      auto L=caplayouts(tips[0],a,sq?0:1);auto O=caplayouts(tips[1],b,0);
      for(auto &l:L)if(roots(l))for(auto &o:O)onlayout(l,o);return;}
      for(int j=0;j<=g[i].w;j++)alloc(i+1,a+string(j,g[i].name),b+string(g[i].w-j,g[i].name));};alloc(0,"","");
   }if(am==0)break;}
 }
};
int main(int argc,char**argv){string filter=argc>1?argv[1]:"";for(auto x:inventories()){if(x.name.rfind(filter,0)!=0)continue;Enum e(x.g);if(argc>2)e.targetW=stoi(argv[2]);if(argc>3)e.dump=true;e.run();auto s=e.stat;cout<<x.name<<" "<<s.layouts<<" "<<s.match<<" "<<s.length<<" "<<s.circuit<<" "<<s.phys<<" "<<s.core<<endl;}}
