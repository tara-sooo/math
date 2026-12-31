#include "areas.h"
#include <array>
#include <map>
#include <fstream>

struct Layout {
    Poly p[2][10];
    vector<Pair> m[10];
};
map<string,Layout> data_set;
struct Neigh {int low,high;bool all;};
struct Cell {
    int v;
    bool full;
    Neigh near[5];
};
int L0,N,ids[5];
L step,rad;
int fl(L a){return int(a/step-(a%step<0));}
struct Grid {
    vector<unsigned char> opt,seen;
    vector<Cell> cells;
    void init(int side){
        opt.assign(N*N,0);seen.assign(N*N,0);cells.clear();
        for(int i=0;i<10;i++)if(allowed>>i&1)for(int j=0;j<tile[side][i].n;j++){
            // All supplied vertices are well inside [-2,3]^2.
            P x=tile[side][i].z[j];
            assert(x.real()>-1.9&&x.real()<2.9&&x.imag()>-1.9&&x.imag()<2.9);
        }
        for(int a=0;a<N;a++)for(int b=0;b<N;b++){
            int v=a*N+b;
            V x{(b-2*L0)*step+step/2,(a-2*L0)*step+step/2};
            if(outside(side,allowed,x,rad))continue;
            Cell p{};p.v=v;p.full=inside(side,allowed,x,rad);
            for(int k=0;k<5;k++){
                V y=g[side][ids[k]].image(x);
                if(outside(1-side,allowed,y,rad))continue;
                opt[v]|=1<<k;
                auto &z=p.near[k];
                int bx=max(0,fl(y.x-rad-10)+2*L0),by=max(0,fl(y.y-rad-10)+2*L0);
                int ex=min(N-1,fl(y.x+rad+10)+2*L0),ey=min(N-1,fl(y.y+rad+10)+2*L0);
                assert(bx<=ex&&by<=ey);
                z.low=by*N+bx;z.high=ey*N+ex;
                z.all=inside(1-side,allowed,y,rad);
            }
            cells.push_back(p);
        }
    }
    int sweep(const Grid &other){
        int num=0;
        for(auto &c:cells){
            int old=opt[c.v],m=old;
            for(int k=0;k<5;k++)if(old>>k&1){
                auto &z=c.near[k];int vals=0;
                int dx=z.high%N-z.low%N;
                for(int i=z.low;i<=z.high;i+=N)
                    for(int j=0;j<=dx;j++)vals|=other.opt[i+j];
                if(!(vals>>k&1))m&=~(1<<k);
                if(z.all&&(vals&~(1<<k))==0)m&=1<<k;
            }
            if(!m&&c.full)return -1;
            num+=m!=old;opt[c.v]=m;
        }
        return num;
    }
    int connected(){
        int steps=0;
        vector<int> q;
        for(int bit=1;bit<=16;bit*=2){
            int root=-1;
            for(auto &c:cells)if(c.full&&opt[c.v]==bit){root=c.v;break;}
            if(root==-1)continue;
            q.clear();q.push_back(root);seen[root]|=bit;
            for(size_t i=0;i<q.size();i++){
                int v=q[i];
                assert(v>N&&v<N*N-N&&v%N>0&&v%N<N-1);
                for(int w:{v-N,v+N,v-1,v+1})if((opt[w]&bit)&&!(seen[w]&bit)){
                    seen[w]|=bit;
                    q.push_back(w);
                }
            }
            for(auto &c:cells)if((opt[c.v]&bit)&&!(seen[c.v]&bit)){
                opt[c.v]&=~bit;
                if(!opt[c.v]&&c.full)return -1;
                steps++;
            }
            for(int v:q)seen[v]=0;
        }
        return steps;
    }
} a,b;
bool possible(int &iteration){
    a.init(0);b.init(1);
    for(iteration=1;iteration<=200;iteration++){
        int x=a.sweep(b),y=b.sweep(a);
        if(x<0||y<0)return false;
        int u=a.connected(),v=b.connected();
        if(u<0||v<0)return false;
        if(!(x+y+u+v))return true;
    }
    return true;
}
int main(int argc,char **argv){
    assert(argc==3);
    L0=stoi(argv[2]);assert(20<=L0&&L0<=1000&&U%(2*L0)==0);
    N=L0*5;step=U/L0;rad=step*71/100+1;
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
        cases++;int iteration;
        if(possible(iteration)){
            cout<<tag<<" "<<allowed<<" "<<omit<<" "<<code<<" "<<iteration<<endl;
            unresolved++;
        }
    }
    assert(f.eof());
    cerr<<"grid "<<L0<<" cases "<<cases<<" unresolved "<<unresolved<<endl;
}

