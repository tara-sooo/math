#include "areas.h"
#include <array>
#include <map>
#include <fstream>

struct Layout {
    Poly p[2][10];
    vector<Pair> m[10];
};
map<string,Layout> data_set;
int ids[5];
int budget;
int mx;
bool possible(int s,V x,int i,int depth,L radius){
    if(--budget<=0)return true;
    V y=g[s][i].image(x);
    radius=radius*2+16;
    if(outside(1-s,allowed,y,radius))return false;
    if(!depth)return true;
    for(int h:ids)if(h!=i){
        V z=g[1-s][h].image(y);
        if(!inside(s,allowed,z,2*radius+16))continue;
        bool ok=false;
        for(int k:ids)if(h!=k&&possible(s,z,k,depth-1,2*radius+16)){
            ok=true;break;
        }
        if(!ok)return false;
        if(budget<=0)break;
    }
    return true;
}
map<string,vector<V>> rims[2];
string forced(int s){
    vector<V> &w=rims[s][tag];
    string f;
    for(int j=0;j<int(w.size());j++){
        V u=w[j],v=w[(j+1)%w.size()];
        for(int t=1;t<256;t+=2){
            V a{(u.x*(256-t)+v.x*t)/256,(u.y*(256-t)+v.y*t)/256};
            int m=0;
            for(int i:ids){
                budget=160;
                if(possible(s,a,i,mx,3))m|=1<<i;
            }
            if(!m)return "!";
            if(m&(m-1))continue;
            char c='A'+__builtin_ctz(m);
            if(f.empty()||f.back()!=c)f.push_back(c);
        }
    }
    return f;
}
bool alternate(string w){
    if(w=="!")return true;
    for(int i:ids)for(int j:ids)if(i!=j){
        int k=0;
        for(char c:w)if(c=='A'+(k%2?j:i))k++;
        if(k>=4)return true;
    }
    return false;
}
int main(int argc,char **argv){
    assert(argc==4);
    mx=stoi(argv[3]);assert(mx<=12);
    ifstream r(argv[2]);
    while(r>>tag){
        for(int s:{0,1}){
            int ct;r>>ct;
            auto &z=rims[s][tag];z.resize(ct);
            for(auto &p:z)r>>p.x>>p.y;
            assert(r);
        }
    }
    for(auto &p:parent)p.read();
    while(cin>>tag){
        auto &m=data_set[tag];
        for(int j=0;j<10;j++){
            for(int side:{0,1})m.p[side][j].read();
            int n;cin>>n;assert(n>0);
            m.m[j].resize(n);
            for(auto &z:m.m[j]){z.f.read();z.b.read();}
        }
    }
    int omit,cases=0,unresolved=0;
    string code,line;
    ifstream f(argv[1]);
    while(f>>tag>>allowed>>omit>>code){
        getline(f,line);
        auto &m=data_set.at(tag);
        int k=0;
        for(int j=0;j<10;j++){
            for(int side:{0,1})tile[side][j]=m.p[side][j];
            if(j==omit||!(allowed>>j&1))continue;
            assert(k<5);
            ids[k++]=j;
            auto &z=m.m[j].at(code[j]-'0');
            g[0][j]=z.f;g[1][j]=z.b;
        }
        assert(k==5);
        cases++;
        string a=forced(0),b=forced(1);
        if(!alternate(a)&&!alternate(b)){
           cout<<tag<<" "<<allowed<<" "<<omit<<" "<<code<<" "<<a<<" "<<b<<endl;
           unresolved++;
        }else cerr<<tag<<" "<<code<<" "<<a<<" "<<b<<endl;
    }
    assert(f.eof());
    cerr<<"cases "<<cases<<" unresolved "<<unresolved<<endl;
}
