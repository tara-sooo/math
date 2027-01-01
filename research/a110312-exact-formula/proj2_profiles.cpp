#include <bits/stdc++.h>
using namespace std;
bool dump=false;int n,hlen,W,nxt[18],sd[18],cp[18],ft[18],d0[18];string w;
int sg[25][17],hc[4096],sc[4096];long long cases,forced,leaves,roots,ok;
map<tuple<int,int,int,int,int>,long long> hist;
struct D{
 int p[18],v[18],f[18];
 int root(int i){while(i!=p[i])i=p[i];return i;}
 bool link(int i,int j){
  i=root(i);j=root(j);int t=v[i],a=f[i];
  if(i==j)return (t==0&&!a)||(t==4&&a==1)||(W==4&&t==8&&!a);
  a+=f[j],t+=v[j];
  if(a>1||t>(W==6||a?4:8))return false;
  p[j]=i;v[i]=t;f[i]=a;return true;
 }
};
struct P{int m[18],b[18];};
int sign2(int x,int y){if(!x||!y||x*y>0)return x?x>0?1:-1:y?y>0?1:-1:0;
 int z=x*x-2*y*y;int h=z>0&&z*z>8*y*y*y*y?1:-1;return x>0?h:-h;}
map<array<int,12>,bool> seen;
bool feasible(P &p){
 array<int,12> nb{};for(int i=0;i<n;i++)nb[sd[i]]|=1<<sd[p.m[i]];
 auto it=seen.find(nb);if(it!=seen.end())return it->second;
 int u[4096]{};for(int s=1;s<4096;s++){
  int v=__builtin_ctz(s),t=nb[v]|u[s&(s-1)];u[s]=t;
  int g=sg[hc[t]-hc[s]+12][sc[t]-sc[s]+8];if(g<0)return seen[nb]=false;
  if(!g)for(int a=t;a;a&=a-1)if(nb[__builtin_ctz(a)]&~s)return seen[nb]=false;
 }
 return seen[nb]=true;
}
// local physical necessary conditions. root_j=genuine cuts on tips/open sides.
bool rootok(D d){
 int group[18],h[5]{},s[5]{},rs[5]{},ws[5]{},ng=0;
 map<int,int> ix;const int gg=W==6?4:3; 
 for(int i=0;i<n;i++){
  if(w[i]=='A'){group[i]=gg;continue;} int v=d.root(i);
  if(!ix.count(v))ix[v]=ng++;
  int g=group[i]=ix[v];if(g>=gg)return false;
  if(w[i]=='F')ws[g]++;else (cp[i]?s[g]:h[g])++; 
 }
 if(ng!=gg)return false;
 int capH[5]{},capS[5]{};for(int g=0;g<gg;g++){
  if(h[g]%2||(h[g]+2*s[g])%4)return false;
  rs[g]=(h[g]+2*s[g])/4;
  if(!((rs[g]==1&&ws[g]==1)||(W==4&&rs[g]==2&&ws[g]==0)))return false;
  capH[g]=(3*rs[g]+ws[g])/2-1;capS[g]=(rs[g]+ws[g])/2+h[g]/2-1;
 }
 capH[gg]=capS[gg]=2;ws[gg]=2;ng++;
 int gmask[5]{},sm=0,hm=0,tm=0;
 for(int i=0;i<n;i++){gmask[group[i]]|=1<<i;(cp[i]?sm:hm)|=1<<i;if(w[i]=='T')tm|=1<<i;}
 // Enumerate only cap root subsets separately and pair compatible group budgets.
 using A5=array<int,5>;vector<A5> opts[2];
 for(int c=0;c<2;c++){
 int cm=c?sm:hm,full=c?4:8, sz=c?n-hlen:hlen,st=c?hlen:0;
 for(int m=cm;m;m=(m-1)&cm){
  int r=__builtin_popcount((unsigned)m),sp=__builtin_popcount((unsigned)(m&tm));
  if(r<2||full+sp>(c?2:4)*r)continue;
  bool good=true;A5 cost{};
  for(int g=0;g<ng;g++){unsigned mm=m&gmask[g];int used=__builtin_popcount(mm);if(used>(c?capS[g]:capH[g])){good=false;break;}cost[g]=__builtin_popcount((unsigned)(mm&tm));}if(!good)continue;
  for(int i=st;i<st+sz;i++)if(m>>i&1){
   int j=nxt[i],count=w[i]=='T';while(!(m>>j&1)){count+=w[j]=='T';j=nxt[j];}
   count+=w[j]=='T'; if(count>(c?2:4)){good=false;break;}
  }if(good)opts[c].push_back(cost);
 }
 sort(opts[c].begin(),opts[c].end());opts[c].erase(unique(opts[c].begin(),opts[c].end()),opts[c].end());
 }
 for(auto a:opts[0])for(auto b:opts[1]){bool good=true;for(int g=0;g<ng;g++)if(a[g]+b[g]+ws[g]>capH[g]+capS[g]){good=false;break;}if(good)return true;}
 return false;
}
int mod8(int t){return (t%8+8)%8;}
struct O{int d,f;};O mult(O a,O b){return {mod8(a.d+a.f*b.d),a.f*b.f};}
O inv(O a){return {mod8(-a.d*a.f),a.f};}
void leaf(D &d,P &p,int c){
 if(!c)return;leaves++;
 if(!feasible(p))return;ok++;
 if(!rootok(d))return;roots++;
 // use same-CCW cap tangents: det same-cap=2bit-1, cross=1-2bit.
 // A sends tangent to (-1)^bit partner tangent regardless of caps.
 auto mu=[&](int i,int j){int f=2*p.b[i]-1;if(cp[i]!=cp[j])f=-f;
  return O{mod8(d0[j]+4*p.b[i]-f*d0[i]),f};};
 O U;for(int i=0;i<hlen;i++)if(cp[p.m[i]]){U=mu(i,p.m[i]);break;}
 O frame[2]={{0,1},inv(U)};
 vector<O> h;for(int i=0;i<n;i++)if(p.m[i]>i){int j=p.m[i];
 h.push_back(mult(mult(frame[cp[j]],mu(i,j)),inv(frame[cp[i]])));}
 int rr=-1,g=8;for(O a:h)if(a.f<0)rr=a.d;
 for(O a:h)g=gcd(g,a.f>0?a.d:a.d-rr);
 hist[{W,n-hlen-4,rr>=0,8/g,c}]++; if(!dump)return;cout<<"L "<<w.substr(0,hlen)<<" "<<w.substr(hlen)<<" "<<8/g<<" |";for(int z=0;z<n;z++)if(z<p.m[z])cout<<" "<<z<<":"<<p.m[z]<<":"<<p.b[z];cout<<endl;
}
void rec(int rem,D d,P p,int c){if(!rem){leaf(d,p,c);return;}
 int i=__builtin_ctz((unsigned)rem);rem^=1<<i;
 for(int s=rem;s;s&=s-1){int j=__builtin_ctz((unsigned)s);bool cross=cp[i]!=cp[j];
  if(!cross&&ft[i]!=ft[j])continue;
  if(cross&&((cp[i]&&ft[i])||(cp[j]&&ft[j])))continue;
  for(int b:{0,1}){auto ds=d;if(!ds.link(i,b?nxt[j]:j)||!ds.link(nxt[i],b?j:nxt[j]))continue;
  p.m[j]=i;p.m[i]=j;p.b[i]=p.b[j]=b;rec(rem^(1<<j),ds,p,c+cross);}
 }
}
void solve(string h,string s){w=h+s;n=w.size();hlen=h.size();W=n-12;
 D d{};P p{};int sdno=-1,rem=(1<<n)-1;for(int i=0;i<n;i++){
  nxt[i]=(i==hlen-1)?0:(i==n-1)?hlen:i+1;cp[i]=i>=hlen;
  if(w[i]=='T')sdno++;sd[i]=sdno;d0[i]=cp[i]?2*(sdno-8):sdno;
  ft[i]=w[i]=='T'&&w[nxt[i]]=='T';d.p[i]=i;d.v[i]=w[i]=='T'?(cp[i]?2:1):0;d.f[i]=w[i]=='F';
 }
 for(int i=0;i<n;i++)if(w[i]=='A'){int j=i-1;if(i==0)j=hlen-1;if(i==hlen)j=n-1;if(!((rem>>i&1)&&(rem>>j&1)))return;
 rem^=(1<<i)|(1<<j);if(!d.link(j,nxt[i]))return;p.m[i]=j;p.m[j]=i;p.b[i]=p.b[j]=1;}
 forced++;rec(rem,d,p,0);
}
int main(int argc,char**argv){dump=argc==2&&string(argv[1])=="--labels";for(int s=0;s<4096;s++)hc[s]=__builtin_popcount((unsigned)(s&255)),sc[s]=__builtin_popcount((unsigned)(s>>8));
for(int p=-12;p<=12;p++)for(int q=-8;q<=8;q++)sg[p+12][q+8]=sign2(p,q);
string h,s;while(cin>>h>>s){cases++;solve(h,s);}
for(auto [k,num]:hist){auto [W,ws,R,e,c]=k;cout<<W<<" "<<ws<<" "<<R<<" "<<e<<" "<<c<<" "<<num<<endl;}
cout<<"counts "<<cases<<" "<<forced<<" "<<leaves<<" "<<ok<<" "<<roots<<"\n";
}
