// B3 exact joint-core checker; compile g++ -O3 -std=c++17 check_core.cpp -o check_core
// Input: python generate.py 1 (or 2). Output: exact cut certificates and counts.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
int nv,ns,nt,nsk,m;
vector<vector<int>> vs,inc;
vector<array<int,3>> boundary,edges;
vector<int> loc,ter,es,lk;
vector<array<int,2>> epairs;
long long masks=0,paired=0,unrejected=0;
map<vector<int>,int> cache;
// E2.1 sign-stability: each closed-outgoing cut supply is 2p+a*q,
// |p|<=3, |q|<=4. Its sign equals the sign at a=5/4.
// We only need NECESSITY of the cut inequality, not sufficiency/max-flow.
int cut_reject(const vector<int>& p){
    auto it=cache.find(p);if(it!=cache.end())return it->second;
    vector<array<int,2>> arcs;
    for(int i=0;i<nt;i++)if(i<p[i]){
        int u=2*boundary[i][2],v=2*boundary[p[i]][2];
        arcs.push_back({u,v+1});arcs.push_back({v,u+1});
    }
    for(int U=1;U<(1<<14);U++){
        int supply=0,in=0,out=0;
        for(int i=0;i<7;i++)supply+=(i<3?8:5)*(((U>>(2*i))&1)-((U>>(2*i+1))&1));
        for(auto a:arcs){int x=(U>>a[0])&1,y=(U>>a[1])&1;out+=x&&!y;in+=!x&&y;}
        if(!out&&(supply>0||(in&&supply==0))){
            cache[p]=U;cout<<"cut "<<U<<" "<<supply<<" "<<in<<" partners";
            for(int x:p)cout<<" "<<x;cout<<"\n";return U;
        }
    }
    cache[p]=0;return 0;
}
pair<int,int> trace(int start){
    int x=start,parity=0;
    for(int j=0;j<=2*m;j++){
        parity^=1;x=lk[x];if(ter[x]>=0)return {ter[x],parity};x=loc[x];
        assert(x>=0);
    }
    abort(); // a degree-one start cannot enter a cycle
}
void evaluate(){
    for(int mask=0;mask<(1<<m);mask++){
        masks++;
        for(int e=0;e<m;e++){
            auto [a,b]=epairs[e];int k=(mask>>e)&1;
            for(int p=0;p<2;p++){lk[2*a+p]=2*b+(p^k);lk[2*b+(p^k)]=2*a+p;}
        }
        vector<int> p(nt,-1);bool ok=true;
        for(int i=0;i<nt;i++)if(p[i]<0){
            auto [j,x]=trace(boundary[i][0]);auto [k,y]=trace(boundary[i][1]);
            if(j==i||j!=k||p[j]>=0||x!=y){ok=false;break;}
            p[i]=j;p[j]=i;
        }
        if(!ok)continue;
        paired++;
        if(!cut_reject(p)){
            unrejected++;
            if(unrejected==1){cout<<"UNREJECTED partners";for(int x:p)cout<<" "<<x;cout<<"\n";}
        }
    }
}
void recurse(int v){
    if(v==nv){
        epairs.assign(m,{-1,-1});
        for(int i=0;i<ns;i++){auto &a=epairs[es[i]];if(a[0]<0)a[0]=i;else a[1]=i;}
        evaluate();return;
    }
    auto a=inc[v];sort(a.begin(),a.end());
    do{for(int j=0;j<(int)a.size();j++)es[vs[v][j]]=a[j];recurse(v+1);}while(next_permutation(a.begin(),a.end()));
}
int main(){
    cin>>nv>>ns>>nt>>nsk;assert(nv==12&&ns==20&&nt==12&&nsk==168);
    vs.resize(nv);for(auto &a:vs){int k;cin>>k;a.resize(k);for(int &x:a)cin>>x;}
    loc.resize(2*ns);for(int &x:loc)cin>>x;
    ter.assign(2*ns,-1);boundary.resize(nt);
    for(int i=0;i<nt;i++){for(int &x:boundary[i])cin>>x;ter[boundary[i][0]]=ter[boundary[i][1]]=i;}
    es.resize(ns);lk.resize(2*ns);
    for(int sk=0;sk<nsk;sk++){
        cin>>m;assert(m==10);edges.resize(m);inc.assign(nv,{});
        for(int i=0;i<m;i++){auto &a=edges[i];for(int &x:a)cin>>x;inc[a[0]].push_back(i);inc[a[1]].push_back(i);}
        for(int v=0;v<nv;v++)assert(inc[v].size()==vs[v].size());
        recurse(0);
    }
    cout<<"summary "<<nsk<<" "<<masks<<" "<<paired<<" "<<unrejected<<" "<<cache.size()<<"\n";
    return unrejected?1:0;
}
