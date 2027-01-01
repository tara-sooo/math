#include <vector>
#include <iostream>
#include <cstdlib>
#include <cstdint>
#include <algorithm>
using U=uint16_t;
int main(int argc,char**argv){
 size_t M=std::atoi(argv[1]),N=std::atoi(argv[2]);int p=std::atoi(argv[3]);std::vector<U>a(M*N),tab(p*p),inv(p);std::cin.read(reinterpret_cast<char*>(a.data()),M*N*sizeof(U));
 for(int i=1;i<p;i++)for(int j=1;j<p;j++){tab[i*p+j]=i*j%p;if((i*j)%p==1)inv[i]=j;}
 size_t k=0;
 for(size_t c=0;c<N && k<M;c++){
  size_t i=k;while(i<M && a[i*N+c]==0)i++;if(i==M)continue;
  if(i!=k)for(size_t j=c;j<N;j++)std::swap(a[i*N+j],a[k*N+j]);
  U *v=a.data()+k*N,*mult=tab.data()+inv[v[c]]*p;
  for(size_t j=c;j<N;j++)v[j]=mult[v[j]];
  for(size_t u=k+1;u<M;u++){U *row=a.data()+u*N;U l=row[c];if(!l)continue;const U *tb=tab.data()+l*p;for(size_t j=c;j<N;j++){int val=row[j]+p-tb[v[j]];row[j]=val>=p?val-p:val;}}
  k++;
 }
 std::cout<<k<<'\n';
}

