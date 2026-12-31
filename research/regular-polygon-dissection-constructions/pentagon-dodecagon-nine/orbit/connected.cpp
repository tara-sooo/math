#include <map>
#include "areas.h"
#include <array>
#include <fstream>
#include <set>
using Row=array<int,10>;
using Table=array<Row,10>;
struct Inventory {
    Poly p[2][10];
    vector<Pair> m[10];
};
map<string,Inventory> layouts;
int dchoice[10];
Table group[10]; // [motion][from][to], one bit per connected component
using Clause=array<unsigned,10>;
vector<Clause> clauses;
int assignments,remaining,omitted;
int height=2;
struct Tree{
    P a[1024],b[1024];
    int n=0,side,budget;
    // For every target other than the one already reserved,
    // find some source which must use it.
    bool add(P x,int j,int skip,int level){
        if(--budget<0||n>=1000)return false;
        a[n++]=x;
        for(int i=0;i<10;i++)if(i!=omitted && i!=skip && (allowed>>i&1)){
            int possible=support[side][i][j];
            if(!possible)continue;
            P y=g[side][i].apply(x);
            int h=0;
            while(h<10&&(!(possible>>h&1)||tile[1-side][h].has(y)<0))h++;
            if(h==10)continue;
            if(!level||tile[1-side][h].has(y)==0)return false;
            bool reserved=false;
            for(int k=0;k<10;k++)if(k!=omitted && k!=i && (allowed>>k&1)){
                int back=support[1-side][k][h];
                if(!back)continue;
                P z=g[1-side][k].apply(y);
                int w=0;
                while(w<10&&(!(back>>w&1)||tile[side][w].has(z)<=0))w++;
                if(w==10)continue;
                int before=n;b[n]=y;
                if(add(z,w,k,level-1)){reserved=true;break;}
                n=before;
                if(budget<=0)return false;
            }
            if(!reserved)return false;
        }
        return true;
    }
    bool test(int s,int j,int k,int depth){
        side=s;n=0;budget=120;
        P x=tile[s][j].sample(k);
        if(!add(x,j,-1,depth))return false;
        for(L r:{1000000LL,10000000LL,100000000LL,100000LL})
            if(prove(s,omitted,n,a,b,r))return true;
        return false;
    }
};
int tree_count=0;
bool restricted(const Clause &sel){
    for(int i=0;i<10;i++)if(sel[i])for(int j=0;j<10;j++){
        for(int s:{0,1})support[s][i][j]=0;
        for(int k=0;k<10;k++){
            if(sel[i]&group[i][j][k])support[0][i][j]|=1<<k;
            if(sel[i]&group[i][k][j])support[1][i][j]|=1<<k;
        }
    }
    for(int j=0;j<trials;j++)for(int s:{0,1})if(witness(s,omitted,j))return true;
    Tree tree;
    for(int d=1;d<=height;d++)for(int a=0;a<trials;a++)for(int s:{0,1})for(int j=0;j<10;j++)
        if((allowed>>j&1)&&tree.test(s,j,a,d)){tree_count++;return true;}
    return false;
}
bool test(int k,Clause selected){
    for(auto &c:clauses){
        bool possible=false;
        for(int i=0;i<10;i++)if(c[i]&selected[i]){possible=true;break;}
        if(!possible)return false;
    }
    if(k==10){
        assignments++;
        if(restricted(selected))return false;
        remaining++;
        return true;
    }
    if(!dchoice[k])return test(k+1,selected);
    bool ok=false;
    for(int h=0;h<dchoice[k];h++){
        selected[k]=1u<<h;
        ok|=test(k+1,selected);
    }
    return ok;
}
int main(int argc,char **argv){
    assert(argc>=2);
    trials=argc>2?stoi(argv[2]):500;limit=256;reduced_mode=true;
    if(argc>3)height=stoi(argv[3]);
    assert(height>=0&&height<=20&&trials>0&&trials<=90000);
    ifstream f(argv[1]);
    for(auto &p:parent)p.read();
    int cases=0,open=0;
    while(cin>>tag){
        assert(!layouts.count(tag));
        auto &x=layouts[tag];
        for(int i=0;i<10;i++){
            x.p[0][i].read();x.p[1][i].read();
            int c;cin>>c;assert(c>=1);x.m[i].resize(c);
            for(auto &p:x.m[i]){p.f.read();p.b.read();}
        }
    }
    string code;
    int omit;
    while(f>>tag>>allowed>>omit>>code){
        cases++;
        clauses.clear();assignments=remaining=0;omitted=omit;
        auto &x=layouts.at(tag);
        Clause selected{};
        for(int i=0;i<10;i++){
            group[i]={};dchoice[i]=0;
            for(int s:{0,1})tile[s][i]=x.p[s][i];
            if(i==omit||!(allowed>>i&1))continue;
            auto &p=x.m[i].at(code[i]-'0');
            g[0][i]=p.f;g[1][i]=p.b;
            f>>dchoice[i];assert(f&&dchoice[i]>0&&dchoice[i]<30);
            selected[i]=(1u<<dchoice[i])-1;
            for(int k=0;k<dchoice[i];k++){
                int n;f>>n;assert(f&&n>0);
                while(n--){
                    int r;f>>r;assert(f&&r>=0&&r<100);
                    group[i][r/10][r%10]=1<<k;
                }
            }
        }
        set<Clause> seen;
        constexpr L r=1000000;
        for(int t=0;t<500;t++)for(int s:{0,1})for(int j=0;j<10;j++)if(allowed>>j&1){
            V a=center(x.p[s][j].sample(t));
            if(!x.p[s][j].contains(a,r))continue;
            Clause c{};
            bool free=false;
            for(int i=0;i<10&&!free;i++)if(selected[i]){
                V b=g[s][i].image(a);
                for(int k=0;k<10;k++)if((allowed>>k&1)&&!x.p[1-s][k].avoids(b,r)){
                    c[i]|=s?group[i][k][j]:group[i][j][k];
                }
                if(c[i]==selected[i])free=true;
            }
            if(!free&&seen.insert(c).second)clauses.push_back(c);
        }
        if(test(0,selected)){
            open++;
            cout<<tag<<" "<<allowed<<" "<<omit<<" "<<code<<" "<<assignments<<" "<<remaining<<endl;
        }
    }
    assert(f.eof());
    cerr<<"cases "<<cases<<" tree "<<tree_count<<" unresolved "<<open<<endl;
}
