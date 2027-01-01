#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <string>
using namespace std;
int nxt[20],side[20],cap[20],ft[20],keyside[12],slen[20],nextP[20];char label[20];int hlen,csign;
uint64_t cases=0,trials=0,endpoint=0,feasible=0,batches=0;int nH=8,nS=4;
int pH[4096],pS[4096]; int psign[25][17];
struct DS{
 int p[20],w[20],f[20];
 int find(int i){while(i!=p[i])i=p[i];return i;}
 bool link(int x,int y){
   x=find(x);y=find(y);
   if(x==y)return (w[x]==4&&f[x]==1)||(w[x]==0&&f[x]==0);
   if(w[x]+w[y]>4||f[x]+f[y]>1)return false;
   p[y]=x;w[x]+=w[y];f[x]+=f[y];return true;
 }
};
struct Pairs{array<int,20> mate;};
bool positive(const Pairs& pm){
 int ns[12]={};for(int i=0;i<20;i++){int j=pm.mate[i];ns[side[i]]|=(1<<side[j]);}
 // b_i=1 for each octagon side, L for square; all atoms must have strictly positive weight
 // Exact doubled bipartite degree lemma; loops need not be doubled in ns.
 int ng[4096];ng[0]=0;
 for(int M=1;M<4096;M++){
   int v=__builtin_ctz(M);int N=ng[M&(M-1)]|ns[v];ng[M]=N;
   int p=pH[N]-pH[M],q=pS[N]-pS[M];
   int s=psign[p+12][q+8]; if(s<0)return false;
   if(s==0){for(int k=0;k<12;k++)if((N>>k&1)&&(ns[k]&~M))return false;}
 }
 return true;
}
void rec(int mask,DS ds,Pairs pm,int cross){
 if(!mask){
  if(!cross)return;
  endpoint++;
  if(positive(pm)){feasible++; if(feasible<=1000000){
   cout<<"ok "<<csign<<" "<<string(label,hlen)<<" "<<string(label+hlen,20-hlen)<<" |";
   for(int i=0;i<20;i++)if(pm.mate[i]>i){cout<<" "<<i<<":"<<pm.mate[i];}cout<<endl;}}
  return;
 }
 int i=__builtin_ctz(mask);mask^=(1<<i);
 for(int sub=mask;sub;sub&=sub-1){int j=__builtin_ctz(sub);
  if(ft[i]||ft[j]){
   if(cap[i]==cap[j] && ft[i]!=ft[j])continue;
   if(cap[i]!=cap[j] && ((cap[i]&&ft[i])||(cap[j]&&ft[j])))continue;
  }
  bool C=cap[i]!=cap[j];
  int rev=C? csign:1;
  DS d2=ds; if(!d2.link(i,rev?nxt[j]:j)||!d2.link(nxt[i],rev?j:nxt[j]))continue;
  pm.mate[i]=j;pm.mate[j]=i;rec(mask^(1<<j),d2,pm,cross+C);
 }
}
void doone(string h,string s){
 string w=h+s;hlen=h.size();assert(w.size()==20);
 int sid=-1;
 DS ds{};Pairs pm{};int rem=(1<<20)-1;
 for(int i=0;i<20;i++){
  label[i]=w[i];nxt[i]=(i==hlen-1)?0:(i==19)?hlen:i+1;
  if(w[i]=='T')sid++;side[i]=sid;cap[i]=i>=hlen;ft[i]=w[i]=='T'&&w[nxt[i]]=='T';
  ds.p[i]=i;ds.w[i]=(w[i]=='T')?(cap[i]?2:1):0;ds.f[i]=(w[i]=='F');
 }
 assert(sid==11);
 for(int i=0;i<20;i++)if(w[i]=='A'){
   int a=(i==0)?hlen-1:(i==hlen)?19:i-1;int b=nxt[i];
   assert((rem>>a&1)&&(rem>>i&1));rem^=1<<a;rem^=1<<i;
   if(!ds.link(a,b))return;
   pm.mate[a]=i;pm.mate[i]=a;
 }
 trials++;
 for(csign=0;csign<2;csign++)rec(rem,ds,pm,0);
}
int exact_sign(int p,int q){
 if(!p||!q||p*q>0)return (p?p>0:q>0)?1:(p||q)?-1:0;
 // sign(p^2-q^2 L^2), L^2=2+2 sqrt(2); irrational
 int a=p*p-2*q*q;int sg=(a>0&&a*a>8*q*q*q*q)?1:-1;
 return p>0?sg:-sg;
}
int main(int argc,char**argv){
 for(int i=0;i<4096;i++){pH[i]=__builtin_popcount(i&255);pS[i]=__builtin_popcount(i>>8);}
 for(int p=-12;p<=12;p++)for(int q=-8;q<=8;q++)psign[p+12][q+8]=exact_sign(p,q);
 string h,s; ifstream fin(argv[1]);
 while(fin>>h>>s){cases++; doone(h,s);if(cases%10000==0)cerr<<cases<<" "<<endpoint<<" "<<feasible<<endl;}
 cout<<"rims "<<cases<<" forced_ok "<<trials<<" endpoints "<<endpoint<<" positive "<<feasible<<endl;
}
