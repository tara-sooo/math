// Conservative enumeration of tilings for affine families of convex tiles.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
using L=int64_t;
using W=__int128_t;
constexpr int H=30000000,F=2*H,Q=H/2;
constexpr L U=100000000000000LL,T=100000000000LL,E=10000;
int wrap(int h){return (h%F+F)%F;}
struct Lin {L a,b;};
struct Range {
    L a=0,b=T;
    bool empty()const{return a>b;}
    // Necessary interval for h(t)>=0. Never round inwards.
    void require(L x,L y){
        x+=E;y+=E;
        if(x>=0&&y>=0)return;
        if(x<0&&y<0){a=T+1;return;}
        if(x<0)a=max(a,L(W(-x)*T/(y-x)));
        else b=min(b,T-L(W(-y)*T/(x-y)));
    }
    void zero(L x,L y){require(x,y);require(-x,-y);}
    void include(Range r){
        if(!r.empty()){a=min(a,r.a);b=max(b,r.b);}
    }
};
struct V{
    L x,y;
    V operator-(V z)const{return {x-z.x,y-z.y};}
    V operator+(V z)const{return {x+z.x,y+z.y};}
    V operator-()const{return {-x,-y};}
};
L dot(V x,V y){return L((W(x.x)*y.x+W(x.y)*y.y)/U);}
V mul(V x,L r){return {L(W(x.x)*r/U),L(W(x.y)*r/U)};}
V perp(V x){return {-x.y,x.x};}
unordered_map<int,V> unit;
Lin lens[100];
int serial,side;
struct Point {
    V a,b;
    const Point* prev;
    int l,h,depth;
    void advance(const Point &p,int label,int dir,V e){
        auto t=lens[label]; l=label; h=dir; prev=&p; depth=p.depth+1;
        assert(depth<=100);
        a=p.a+mul(e,t.a);b=p.b+mul(e,t.b);
    }
};
bool near(const Point &p,const Point &q){
    V a=p.a-q.a,b=p.b-q.b;
    return max({abs(a.x),abs(a.y),abs(b.x),abs(b.y)})<=E;
}
void together(Range &r,const Point &p,const Point &q){
    r.zero(p.a.x-q.a.x,p.b.x-q.b.x);
    r.zero(p.a.y-q.a.y,p.b.y-q.b.y);
}
// Exact zero tests used for incidences are discharged independently by exact.py.
set<vector<int>> checks;
void identity(const Point &p,const Point &q,int h){
    if(&p==&q)return;
    map<pair<int,int>,int> terms;
    auto fill=[&](const Point* z,int k){
        for(;z->prev;z=z->prev){
            int t=wrap(z->h-h);
            if(t==Q||t==3*Q)continue;
            if(t>H)t=F-t;
            int w=k;
            if(t>Q){t=H-t;w=-w;}
            terms[{z->l,t}]+=w;
        }
    };
    fill(&p,1);fill(&q,-1);
    vector<int> v;
    for(auto [cp,w]:terms)if(w){
        v.push_back(cp.first);v.push_back(cp.second);v.push_back(w);
    }
    if(!v.empty())checks.insert(v);
}
constexpr int N=14;
struct Shape {
    int n,e[N],l[N],a[N];
    int prev(int j)const{return j==0?n-1:j-1;}
    void read(){
        cin>>n;assert(cin&&n>=3&&n<=N);
        for(int i=0;i<n;i++)cin>>l[i]>>e[i];
        for(int i=0;i<n;i++){
            a[i]=wrap(e[prev(i)]+H-e[i]);assert(a[i]>0&&a[i]<H);
        }
    }
};
struct Piece {
    Point z[N];
    int e[N],n,r,s,orig;
    V norm[N];
    int next(int i)const{return i+1==n?0:i+1;}
    int prev(int i)const{return i==0?n-1:i-1;}
    void put(const Shape &p,int j,int sign,int ray,const Point &o){
        n=p.n;s=sign;
        r=wrap(ray-(s==1?p.e[j]:H-p.e[p.prev(j)]));
        z[0]=o;
        for(int i=0;i<n;i++){
            if(!j)orig=i;
            int k=s==1?j:p.prev(j);
            e[i]=wrap(r+s*p.e[k]+(s==1?0:H));
            V u=unit.at(e[i]); norm[i]=perp(u);
            if(i+1<n)z[i+1].advance(z[i],p.l[k],e[i],u);
            j=s==1?(j+1)%n:k;
        }
    }
    void contains(const Piece &b,Range &d)const{
        for(int i=0;i<n&&!d.empty();i++)for(int j=0;j<b.n;j++){
            d.require(dot(b.z[j].a-z[i].a,norm[i]),dot(b.z[j].b-z[i].b,norm[i]));
            if(d.empty())break;
        }
    }
    void outside(const Piece &b,Range r,Range &hull)const{
        for(int i=0;i<n;i++){
            if(hull.a==r.a&&hull.b==r.b)return;
            Range d=r;
            for(int j=0;j<b.n;j++){
                d.require(dot(z[i].a-b.z[j].a,norm[i]),dot(z[i].b-b.z[j].b,norm[i]));
                if(d.empty())break;
            }
            hull.include(d);
        }
    }
};
Shape input[12];
Piece pos[11]; // index 10 is the receiving polygon
int active[11];
struct Choice{int i,j;};
struct Tie{const Point *p,*q;};
vector<Tie> contacts;
struct Sector{int start,end; const Point *x; bool interior;};
struct Gap {
    const Point *p=nullptr;
    int h=0;
    vector<Choice> options;
    vector<Sector> fan;
    vector<pair<const Point*,Range>> extra;
};
unordered_map<L,bool> memo;
bool complete(int mask,int a){
    if(a<=0)return a==0;
    if(!mask)return false;
    L key=L(a)*1024+mask;
    auto it=memo.find(key);if(it!=memo.end())return it->second;
    int i=__builtin_ctz(mask),rest=mask^(1<<i);
    bool ok=complete(rest,a);
    auto &p=input[i];
    for(int j=0;!ok&&j<p.n;j++)ok=complete(rest,a-p.a[j]);
    memo[key]=ok;
    return ok;
}
void certify(const Gap &g){
    for(auto w:g.fan){
        if(w.interior)identity(*g.p,*w.x,w.start+Q);
        else if(near(*g.p,*w.x)){
            identity(*g.p,*w.x,0);identity(*g.p,*w.x,Q);
        }
    }
}
bool same(const Point &x,const Point &p){
    if(near(x,p))return true;
    for(auto r:contacts)if(r.p==&p && r.q==&x)return true;
    return false;
}
bool positive(L x,L y,Range d){
    return W(x-E)*(T-d.a)+W(y-E)*d.a>0&&W(x-E)*(T-d.b)+W(y-E)*d.b>0;
}
long long nodes,stuck,leaves,extra_count,wins;
bool find_gap(int depth,int mask,Range d,Gap &ans){
    size_t best=10000;
    for(int a=0;a<=depth;a++){
        auto &poly=pos[active[a]];
        for(int b=0;b<poly.n;b++){
            auto &p=poly.z[b];
            vector<Sector> fan;
            bool skip=false;
            for(int k=0;k<=depth;k++){
                auto &q=pos[active[k]];
                int i=0;
                for(;i<q.n;i++)if(same(q.z[i],p)){
                    if(k<a&&near(q.z[i],p)){skip=true;break;}
                    int u=q.e[i],v=wrap(q.e[q.prev(i)]+H);
                    if(k==0)swap(u,v);
                    fan.push_back({u,v,&q.z[i],false});break;
                }
                if(skip)break;
                if(i==q.n)for(i=0;i<q.n;i++){
                    auto &x=q.z[i],&y=q.z[q.next(i)];
                    if(abs(dot(p.a-x.a,q.norm[i]))>E||abs(dot(p.b-x.b,q.norm[i]))>E)continue;
                    V t=-perp(q.norm[i]);
                    if(positive(dot(p.a-x.a,t),dot(p.b-x.b,t),d)&&positive(dot(y.a-p.a,t),dot(y.b-p.b,t),d)){
                        int u=q.e[i],v=wrap(u+H);
                        if(k==0)swap(u,v);
                        fan.push_back({u,v,&x,true});break;
                    }
                }
            }
            if(skip)continue;
            for(auto f:fan){
                int h=f.end,angle=F;
                for(auto s:fan)angle=min(angle,wrap(s.start-h));
                if(angle==0||angle>=H)continue;
                Gap g;g.p=&p;g.h=h;
                if(complete(mask,angle)){
                    for(int k=0;k<10&&g.options.size()<best;k++)if(mask>>k&1){
                        auto &w=input[k];
                        for(int j=0;j<w.n;j++)if(complete(mask^(1<<k),angle-w.a[j]))
                            g.options.push_back({k,j});
                    }
                    if(g.options.size()>=best)continue;
                }
                for(int k=1;k<=depth;k++){
                    auto &q=pos[active[k]];
                    for(int j=0;j<q.n;j++)if(wrap(q.e[j]-h)<angle&&!same(q.z[j],p)){
                        Range r=d;together(r,p,q.z[j]);
                        if(!r.empty())g.extra.push_back({&q.z[j],r});
                    }
                }
                size_t count=g.options.size()+g.extra.size();
                if(count>=best)continue;
                g.fan=fan;
                best=count;ans=move(g);
                if(!best){certify(ans);return false;}
            }
        }
    }
    if(!ans.p){stuck++;return false;}
    certify(ans);return true;
}
struct Relative{
    int r,s;
    V a,b;
    Range d;
};
vector<Relative> saved[10][10];
void finish(Range d){
    leaves++;
    for(int i=0;i<10;i++)for(int j=0;j<i;j++){
        auto &p=pos[i],&q=pos[j];
        V x=unit.at(p.r),y=perp(x);
        auto local=[&](V z)->V{return {dot(z,x),p.s*dot(z,y)};};
        auto &u=p.z[p.orig],&v=q.z[q.orig];
        Relative z{wrap(p.s*(q.r-p.r)),p.s*q.s,local(v.a-u.a),local(v.b-u.b),d};
        if(!side){saved[i][j].push_back(z);continue;}
        for(auto w:saved[i][j])if(w.r==z.r&&w.s==z.s){
            Range r{max(d.a,w.d.a),min(d.b,w.d.b)};
            r.zero(z.a.x-w.a.x,z.b.x-w.b.x);
            r.zero(z.a.y-w.a.y,z.b.y-w.b.y);
            if(!r.empty()){
                if(!wins)cerr<<"candidate "<<serial<<" "<<i<<" "<<j<<" "<<r.a<<" "<<r.b<<endl;
                wins++;
            }
        }
    }
}
void dfs(int mask,int depth,Range d){
    nodes++;
    if(!mask){finish(d);return;}
    Gap g;
    if(!find_gap(depth,mask,d,g))return;
    for(auto [q,h]:g.extra){
        extra_count++;
        contacts.push_back({g.p,q});dfs(mask,depth,h);contacts.pop_back();
    }
    for(auto [k,j]:g.options)for(int s:{1,-1}){
        auto &p=pos[k];p.put(input[k],j,s,g.h,*g.p);
        Range r=d;
        pos[10].contains(p,r);
        for(int i=1;i<=depth&&!r.empty();i++){
            auto &q=pos[active[i]];
            Range hull{T+1,-1};
            p.outside(q,r,hull);q.outside(p,r,hull);r=hull;
        }
        if(r.empty())continue;
        active[depth+1]=k;
        dfs(mask^(1<<k),depth+1,r);
    }
}
int main(){
    int n;cin>>n;
    while(n--){
        int h;V v;cin>>h>>v.x>>v.y;unit[h]=v;
    }
    int failures=0;
    while(cin>>serial>>n){
        assert(n<100);
        for(int i=0;i<n;i++){
            cin>>lens[i].a>>lens[i].b;assert(lens[i].a<=3*U&&lens[i].b<=3*U);
        }
        for(auto &p:input)p.read();
        checks.clear();memo.clear();wins=0;
        for(auto &a:saved)for(auto &b:a)b.clear();
        for(side=0;side<2;side++){
            auto &shape=input[10+side];
            pos[10].put(shape,0,1,shape.e[0],Point{});
            active[0]=10;
            nodes=leaves=stuck=extra_count=0;
            dfs(1023,0,Range{});
            cerr<<serial<<" "<<side<<" nodes "<<nodes<<" tilings "<<leaves
                <<" extra "<<extra_count<<" stuck "<<stuck<<" matches "<<wins<<endl;
            if(!leaves||stuck||wins)failures++;
        }
        for(auto &v:checks){
            cout<<serial;
            for(auto u:v)cout<<" "<<u;
            cout<<"\n";
        }
    }
    return failures?1:0;
}
