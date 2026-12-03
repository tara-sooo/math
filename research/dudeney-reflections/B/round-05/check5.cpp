// Exact necessary checker, B4.  g++ -O3 -std=c++17 check.cpp -o check
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
struct V{int d,a,row,first;};
struct Term{int a,b,row;};
vector<V> t,s;vector<Term> terms;
int local[40],term[40],linkflag[40],group[10],slot[10],rowT[64],rowS[64];
uint64_t coarse=0,angle_ok=0,perms=0,assignments=0,paired=0,unrejected=0;
map<array<int,12>,int> certificates;
int cut(const array<int,12>& p){
    auto it=certificates.find(p);if(it!=certificates.end())return it->second;
    int adj[7]={};
    for(int i=0;i<12;i++)if(i<p[i]){int u=terms[i].row,v=terms[p[i]].row;adj[u]|=1<<v;adj[v]|=1<<u;}
    for(int P=1;P<128;P++){
        int Q=0;for(int u=0;u<7;u++)if(P>>u&1)Q|=adj[u];
        if(P&Q)continue;
        int b=0;bool neg=false;
        for(int u=0;u<7;u++){int y=((P>>u)&1)-((Q>>u)&1);b+=(u<3?8:5)*y;}
        for(int i=0;i<12;i++)if(i<p[i]){int u=terms[i].row,v=terms[p[i]].row;int c=((P>>u)&1)-((Q>>u)&1)+((P>>v)&1)-((Q>>v)&1);assert(c<=0);neg|=c<0;}
        if(b>0||(b==0&&neg)){certificates[p]=P;cout<<"rowcut "<<P<<" "<<Q<<" "<<b<<" "<<neg;for(int x:p)cout<<" "<<x;cout<<'\n';return P;}
    }
    certificates[p]=0;cout<<"SURVIVOR";for(int x:p)cout<<" "<<x;cout<<'\n';return 0;
}
inline pair<int,int> trace(int f){
    int n=0;
    do{f=linkflag[f];++n;if(term[f]>=0)return {term[f],n&1};f=local[f];assert(f>=0);}while(n<=20);
    abort();
}
void flags(){
    ++perms;
    for(int mask=0;mask<1024;mask++){
        ++assignments;
        for(int i=0;i<10;i++){
            int a=2*i,b=2*slot[i]+((mask>>i)&1);linkflag[a]=b;linkflag[a+1]=b^1;linkflag[b]=a;linkflag[b^1]=a+1;
        }
        array<int,12> p;p.fill(-1);bool ok=true;
        for(int i=0;i<12;i++)if(p[i]<0){auto [j,x]=trace(terms[i].a);auto [k,y]=trace(terms[i].b);if(j==i||j!=k||p[j]>=0||x!=y){ok=false;break;}p[i]=j;p[j]=i;}
        if(ok){++paired;if(!cut(p)){++unrejected;if(true){cout<<"record mask "<<mask<<" slots";for(int x:slot)cout<<" "<<x;cout<<" partners";for(int x:p)cout<<" "<<x;cout<<'\n';}}}
    }
}
void expand(int g){
    if(g==6){flags();return;}
    vector<int> idx,seq;
    for(int i=0;i<10;i++)if(group[i]==g)idx.push_back(i);
    for(int j=0;j<s[g].d;j++)seq.push_back(s[g].first+j);
    assert(idx.size()==seq.size());
    do{for(int i=0;i<(int)idx.size();i++)slot[idx[i]]=seq[i];expand(g+1);}while(next_permutation(seq.begin(),seq.end()));
}
bool hall(){
    int n[6]={},N[64]={};
    for(int v=0;v<6;v++)for(int j=0;j<t[v].d;j++)n[v]|=1<<group[t[v].first+j];
    for(int U=1;U<64;U++){int k=__builtin_ctz(U);N[U]=N[U^(1<<k)]|n[k];}
    for(int U=1;U<64;U++){
        int delta=rowS[N[U]]-rowT[U];
        if(delta<0||(delta==0&&(N[63^U]&N[U])))return false;
    }
    return true;
}
void read_place(vector<V>& vs,int start){
    int k=start;vs.resize(6);
    for(auto &v:vs){cin>>v.d>>v.a>>v.row;v.first=k;k+=v.d;}
    assert(k==start+10);
    for(int i=0;i<6;i++){
        V v=vs[i],w=vs[(i+1)%6];
        for(int j=0;j<v.d-1;j++){int a=2*(v.first+j)+1,b=a+1;local[a]=b;local[b]=a;}
        int a=2*(v.first+v.d-1)+1,b=2*w.first;
        term[a]=term[b]=terms.size();terms.push_back({a,b,v.row});
    }
}
int main(){
    string name;int n,m;cin>>name>>n>>m;assert(n==6&&m==6);
    fill(local,local+40,-1);fill(term,term+40,-1);read_place(t,0);read_place(s,10);
    for(int U=1;U<64;U++){int k=__builtin_ctz(U);rowT[U]=rowT[U^(1<<k)]+t[k].a;rowS[U]=rowS[U^(1<<k)]+s[k].a;}
    int j=0;for(int v=0;v<6;v++)for(int i=0;i<s[v].d;i++)group[j++]=v;
    do{++coarse;if(hall()){++angle_ok;expand(0);}}while(next_permutation(group,group+10));
    cout<<"summary "<<name<<" "<<coarse<<" "<<angle_ok<<" "<<perms<<" "<<assignments<<" "<<paired<<" "<<unrejected<<" "<<certificates.size()<<'\n';
}
