#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using V=array<int,4>; const int NN=28,KK=17;
int P,K,N,NA,invp[300],binomk[KK][KK]; V pt[NN], U[NN];int requiredV[NN],M[2][KK][KK];
int plusm(int a,int b){int p=a+b;return p>=P?p-P:p;}
int minusm(int a,int b){int p=a-b;return p<0?p+P:p;}
int neg(int a){return a?P-a:0;}
int dot(V a,V b){return (a[0]*b[0]+a[1]*b[1]+a[2]*b[2]+a[3]*b[3])%P;}
V op(V a,V b,int f){for(int j=0;j<4;j++)a[j]=f==1?plusm(a[j],b[j]):minusm(a[j],b[j]);return a;}
V scaled(V a,int r){for(int &x:a)x=(x*r)%P;return a;}
int code(V a,int d){int r=0;for(int j=0;j<d;j++)r=r*P+a[j];return r;}
int signcode(V a,int d){int r=0,s=0;for(int j=0;j<d;j++){r=r*P+a[j];s=s*P+neg(a[j]);}return min(r,s);}
struct Point {V x;int m[2][KK];};
vector<Point> dirs;
void addDir(V v){
 int aa=(v[0]*v[0]+v[1]*v[1])%P,bb=(v[2]*v[2]+v[3]*v[3])%P;if(aa!=bb)return;
 Point z;z.x=v;
 for(int g=0;g<2;g++){int A[KK]={1},B[KK]={1};for(int j=1;j<=K;j++){A[j]=A[j-1]*v[2*g]%P;B[j]=B[j-1]*v[2*g+1]%P;}
 for(int k=0;k<=K;k++){int val=0;for(int i=0;i<=k;i++)val=plusm(val,(((binomk[k][i]*M[g][k][i])%P*A[i])%P*B[k-i])%P);z.m[g][k]=val;}}
 dirs.push_back(z);
}
void makeDirs(){for(int pivot=0;pivot<4;pivot++){V a{};a[pivot]=1;
 int n=1;for(int k=pivot+1;k<4;k++)n*=P;for(int j=0;j<n;j++){int q=j;for(int k=pivot+1;k<4;k++){a[k]=q%P;q/=P;}addDir(a);}}}
long long nr=0,ncase=0,ns[5]={},nterm[5]={};int support[4];
bool checked(const Point &v,int c,int d){int aa[KK]={1},bb[KK]={1};int sA=(v.m[0][2]+2*c*v.m[0][1]+v.m[0][0]*c*c)%P,sB=(v.m[1][2]+2*d*v.m[1][1]+v.m[1][0]*d*d)%P;if(sA!=sB)return false;
 for(int j=1;j<=K;j++){aa[j]=aa[j-1]*c%P;bb[j]=bb[j-1]*d%P;}
 for(int k=4;k<=K;k+=2){int val=0;for(int j=0;j<=k;j++)val+=binomk[k][j]*((v.m[0][j]*aa[k-j]-v.m[1][j]*bb[k-j])%P);if(val%P)return false;}return true;}
int firstMissing(const V *L,int d){int key[NN];for(int i=0;i<N;i++)key[i]=signcode(L[i],d);
 for(int i=0;i<N;i++)if(requiredV[i] && key[i]){bool eq=false;for(int j=0;j<N;j++)if(i!=j && key[i]==key[j]){eq=true;break;}if(!eq)return i;}return -1;}
void lineTree(const V *L,const V *basis,int d){ns[d]++;int i=firstMissing(L,d);if(i<0){nterm[d]++;
 cout<<"SUB "<<d;for(int j=0;j<4;j++)cout<<' '<<support[j];for(int j=0;j<4;j++)for(int k=0;k<d;k++)cout<<' '<<basis[j][k];cout<<'\n';return;}
 if(d==2)return;
 vector<int> seen;
 auto cut=[&](V rel){int pivot=0;while(pivot<d && !rel[pivot])pivot++;if(pivot==d)abort();rel=scaled(rel,invp[rel[pivot]]);int rep=code(rel,d);if(find(seen.begin(),seen.end(),rep)!=seen.end())return;seen.push_back(rep);
 V L1[NN],b1[4];
 auto red=[&](V row){V out{};for(int h=0,k=0;h<d;h++)if(h!=pivot){out[k++]=minusm(row[h],row[pivot]*rel[h]%P);}return out;};
 for(int j=0;j<N;j++)L1[j]=red(L[j]);for(int j=0;j<4;j++)b1[j]=red(basis[j]);lineTree(L1,b1,d-1);};
 cut(L[i]);for(int j=0;j<N;j++)if(j!=i){cut(op(L[i],L[j],1));cut(op(L[i],L[j],-1));}}
int main(){cin>>P>>K;N=NA=0;for(int g=0;g<2;g++){int n;cin>>n;for(int i=0;i<n;i++){int x,y,f;cin>>x>>y>>f;V v{};v[g*2]=x;v[g*2+1]=y;pt[N]=v;requiredV[N++]=f;}if(!g)NA=n;for(int k=0;k<=K;k++)for(int i=0;i<=k;i++)cin>>M[g][k][i];}
 if(N>NN || K>=KK)abort();
 for(int i=1;i<P;i++)for(int j=1;j<P;j++)if(i*j%P==1)invp[i]=j;
 for(int k=0;k<=K;k++){binomk[k][0]=binomk[k][k]=1;for(int i=1;i<k;i++)binomk[k][i]=plusm(binomk[k-1][i-1],binomk[k-1][i]);}makeDirs();
 V b0[4]={};for(int j=0;j<4;j++)b0[j][j]=1;
 for(int i=0;i<NA;i++)for(int j=NA;j<N;j++){V E=op(pt[i],pt[j],-1);
 for(int k=0;k<N;k++)for(int l=k+1;l<N;l++){ncase++;support[0]=i;support[1]=j;support[2]=k;support[3]=l;
 V c=scaled(op(op(pt[k],pt[l],1),scaled(E,(k>=NA)+(l>=NA)),1),P-invp[2]),d=op(c,E,1);
 for(int n=0;n<N;n++)U[n]=op(pt[n],n<NA?c:d,1);
 for(auto &v:dirs){int c0=dot(c,v.x),d0=dot(d,v.x);if(!checked(v,c0,d0))continue;
 V Lv[NN];for(int n=0;n<N;n++){Lv[n]={};Lv[n][0]=dot(U[n],v.x);}if(firstMissing(Lv,1)>=0)continue;nr++;cout<<"PT "<<i<<' '<<j<<' '<<k<<' '<<l;for(auto t:v.x)cout<<' '<<t;cout<<'\n';}
 lineTree(U,b0,4);
 }}
 cerr<<"P="<<P<<" directions="<<dirs.size()<<" offset cases="<<ncase<<" rational survivors="<<nr<<" linear subspaces D=2,3,4:"<<nterm[2]<<","<<nterm[3]<<","<<nterm[4]<<" nodes "<<ns[2]<<","<<ns[3]<<","<<ns[4]<<"\n";
}

