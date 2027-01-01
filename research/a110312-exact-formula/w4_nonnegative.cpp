#include <bits/stdc++.h>
using namespace std;
int nxt[16],sd[16],wt[16],cc[16],AAt[16],ft[16],mm[16],bit[16],di[16],he,wsq,sz[12];
int hc[4096],sc[4096],sig[25][17];
long long rims=0,matches=0,positive=0;
struct D{int p[16];D(){iota(p,p+16,0);}int f(int i){return i==p[i]?i:p[i]=f(p[i]);}void join(int i,int j){p[f(i)]=f(j);}};
map<array<int,12>,bool> pc;
bool pos(){array<int,12> nb{};for(int i=0;i<16;i++)nb[sd[i]]|=1<<sd[mm[i]];
auto v=pc.find(nb);if(v!=pc.end())return v->second;
int un[4096]{};for(int s=1;s<4096;s++){int j=__builtin_ctz(s),t=nb[j]|un[s&(s-1)];un[s]=t;int z=sig[hc[t]-hc[s]+12][sc[t]-sc[s]+8];
if(z<0)return pc[nb]=false;if(!z)for(int a=t;a;a&=a-1)if(nb[__builtin_ctz(a)]&~s)return pc[nb]=false;}
return pc[nb]=true;}
struct G{int ts,vs,w,ang,cm,mask;G operator+(G a)const{return {ts+a.ts,vs+a.vs,w+a.w,ang+a.ang,cm|a.cm,mask|a.mask};}};
int R(G g){return (g.ts+2*g.vs)/4;}
bool valid(G g,int chi){int v=g.ts+2*g.vs;return !(v%4)&&R(g)>=chi&&(R(g)+g.w)%2==0&&(R(g)>0||g.w>0);}
struct L{int p,f;};int mod8(int x){return (x%8+8)%8;}L mul(L a,L b){return {mod8(a.p+a.f*b.p),a.f*b.f};}L inv(L a){return {mod8(-a.f*a.p),a.f};}
pair<int,int> vis(int cm){
 const L id{0,1};L U=id;
 auto mu=[](int i,int j){int b=bit[i],f=(cc[i]==cc[j]?1:-1)*(2*b-1);return L{mod8(di[j]+4*b-f*di[i]),f};};
 if(cm)for(int i=0;i<he;i++)if(mm[i]>=he){U=mu(i,mm[i]);break;}
 L fr[2]={id,inv(U)};vector<L> h;for(int i=0;i<16;i++)if(mm[i]>i){int j=mm[i];h.push_back(mul(mul(fr[cc[j]],mu(i,j)),inv(fr[cc[i]])));}
 int a=-1,g=8;for(L z:h)if(z.f<0)a=z.p;for(L z:h)g=gcd(g,z.f==1?z.p:z.p-a);
 return {a>=0,8/g};
}
bool rootMap=false;
map<tuple<int,int,int,int,int,int,int>,long long> out;
// geometric true root checks, including local exact angle budget s_P<=r-chi. 
bool roots(const vector<pair<G,int>>& ps){
 int ng=ps.size();int ct[16];array<int,4>ph{},ss{},sS{},wF{};
 if(ng>4)return false;
 for(int g=0;g<ng;g++){
  auto [z,chi]=ps[g];int r=R(z);ph[g]=(3*r+z.w)/2-chi;ss[g]=(r+z.w)/2+z.ts/2-chi;sS[g]=r-chi;wF[g]=z.w;
  for(int j=0;j<16;j++)if(z.mask>>j&1)ct[j]=g;
 }
 // root choices of cap-by-cyclic-site consist only current (small) marks.
 array<int,4> zero{};array<vector<array<int,4>>,2> opts;
 for(int cp:{0,1}){
  int start=cp?he:0,n=cp?16-he:he,M=cp?2:4;
  for(int m=1;m<(1<<n);m++){
   if(__builtin_popcount((unsigned)m)<2)continue;array<int,4>a{},st{};bool ok=true;
   for(int j=0;j<n;j++)if(m>>j&1){int i=start+j,k=ct[i];if(++a[k]>(cp?ss:ph)[k]){ok=false;break;}if(wt[i]&&++st[k]>sS[k]&&cp){ok=false;break;}}
   if(!ok)continue;
   for(int j=0;j<n;j++)if(m>>j&1){int i=start+j,k=nxt[i];int t=!!wt[i];while(!(m>>(k-start)&1)){t+=!!wt[k];k=nxt[k];}t+=!!wt[k];if(t>M){ok=false;break;}}
   if(ok)opts[cp].push_back(st);
  }
  sort(opts[cp].begin(),opts[cp].end());opts[cp].erase(unique(opts[cp].begin(),opts[cp].end()),opts[cp].end());
 }
 for(auto h:opts[0])for(auto s:opts[1]){bool ok=true;for(int g=0;g<ng;g++)if(h[g]+s[g]+wF[g]>ph[g]+ss[g])ok=false;if(ok)return true;}
 return false;
}
map<array<int,4>,bool> rcache;
bool rootCached(const vector<pair<G,int>>& ps){
 array<int,4> k{};int i=0;for(auto [z,x]:ps)k[i++]=z.mask|(x<<16);
 sort(k.begin(),k.end());auto f=rcache.find(k);if(f!=rcache.end())return f->second;
 return rcache[k]=roots(ps);
}
void groups(vector<G>&v,int mask,vector<pair<G,int>>& gs,int a,int b,int nc,int e,int rf,int ord){
 if(a+b>2)return;
 if(!mask){if(a+b<1||(!nc&&!a))return;
  if(!nc){bool bridge=false;for(auto [g,chi]:gs)if(chi==0&&g.cm==3)bridge=true;if(!bridge)return;}
  if(rootMap&&!rootCached(gs))return;
  out[{nc>0,a,b,rf,e,ord,wsq}]++;return;
 }
 int j=__builtin_ctz(mask);auto g=v[j];mask^=1<<j;
 if(valid(g,0)&&g.ang%8==0){gs.push_back({g,0});groups(v,mask,gs,a,b+1,nc,e,rf,ord);gs.pop_back();}
 for(int m=mask;m;m&=m-1){int k=__builtin_ctz(m);if((g.ang-v[k].ang)%8&&(g.ang+v[k].ang)%8)continue;
  auto z=g+v[k];if(!valid(z,0))continue;
  gs.push_back({z,0});groups(v,mask^(1<<k),gs,a+1,b,nc,e,rf,max(ord,8/gcd(8,g.ang)));gs.pop_back();
 }
}
void leaf(int nc){matches++;if(!pos())return;positive++;
 vector<pair<int,int>> pp;for(int i=0;i<16;i++)if(mm[i]>i)pp.push_back({i,mm[i]});
 for(unsigned m=0;m<256;m++){
  D ds;for(int j=0;j<8;j++){auto[i,k]=pp[j];bool b=m>>j&1;bit[i]=bit[k]=b;ds.join(i,b?nxt[k]:k);ds.join(nxt[i],b?k:nxt[k]);}
  G gs[16]{};int n=0;for(int i=0;i<16;i++){int j=ds.f(i);gs[j].ts+=(wt[i]==1);gs[j].vs+=(wt[i]==2);gs[j].w+=(wt[i]==0);
   gs[j].ang+=wt[i]==1?3:wt[i]==2?-2:cc[i]?-4:4;gs[j].cm|=1<<cc[i];gs[j].mask|=1<<i;}
  vector<G> v;for(G z:gs)if(z.mask)v.push_back(z);n=v.size();if(n<3||n>6)continue;
  auto[rf,e]=vis(nc);if(!nc)rf=e=-1;
  for(int j=0;j<n;j++){if(!valid(v[j],1)||v[j].ang%8)continue;for(int k=j+1;k<n;k++){if(!valid(v[k],1)||v[k].ang%8)continue;
   vector<pair<G,int>> corps{{v[j],1},{v[k],1}};groups(v,((1<<n)-1)^(1<<j)^(1<<k),corps,0,0,nc,e,rf,1);
  }}
 }
}
void rec(int mask,int nc){if(!mask){leaf(nc);return;}int i=__builtin_ctz(mask);mask^=1<<i;
 for(int m=mask;m;m&=m-1){int j=__builtin_ctz(m);bool c=cc[i]!=cc[j];
 if(!c&&ft[i]!=ft[j])continue;if(c&&((cc[i]&&ft[i])||(cc[j]&&ft[j])))continue;
 mm[i]=j;mm[j]=i;rec(mask^(1<<j),nc+c);
 }}
void solve(string h,string s){rims++;rcache.clear();string w=h+s;he=h.size();wsq=s.size()-4;int k=-1;for(int i=0;i<16;i++){
 nxt[i]=i==he-1?0:i==15?he:i+1;cc[i]=i>=he;wt[i]=w[i]=='T'?(cc[i]?2:1):0;
 if(w[i]=='T')k++;sd[i]=k;di[i]=k<8?k:2*(k-8);ft[i]=w[i]=='T'&&w[nxt[i]]=='T';}
 rec((1<<16)-1,0);
}
int main(int argc,char**v){rootMap=argc>=2&&string(v[1])=="--root";for(int s=0;s<4096;s++)hc[s]=__builtin_popcount((unsigned)(s&255)),sc[s]=__builtin_popcount((unsigned)(s>>8));
 for(int p=-12;p<=12;p++)for(int q=-8;q<=8;q++){int z;if(!p||!q||p*q>0)z=p?(p>0?1:-1):q?(q>0?1:-1):0;else{int a=p*p-2*q*q;z=a>0&&a*a>8*q*q*q*q?1:-1;if(p<0)z=-z;}sig[p+12][q+8]=z;}
 string h,s;while(cin>>h>>s)solve(h,s);
 for(auto [key,num]:out){auto [nc,a,b,rf,e,d,wsq]=key;cout<<nc<<" "<<a<<" "<<b<<" "<<rf<<" "<<e<<" "<<d<<" "<<wsq<<" "<<num<<"\n";}
 cerr<<"rims/pairings/length-feasible "<<rims<<" "<<matches<<" "<<positive<<endl;
}
