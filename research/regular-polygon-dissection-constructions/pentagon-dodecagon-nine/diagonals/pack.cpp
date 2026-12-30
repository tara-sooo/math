// Translation strip checker. Use assertions and trap signed overflow.
// Compile with g++ -std=c++17 -O3 -ftrapv pack.cpp -o pack
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <set>
#include <string>
#include <tuple>
#include <vector>

using namespace std;
using I = long long;
using W = __int128_t;

int s3(W a,W b) {
    if (!a && !b) return 0;
    return (a*a > 3*b*b ? a : b)>0 ? 1 : -1;
}

// a + b sqrt(3) + c sqrt(2) + d sqrt(6)
struct K {
    I a=0,b=0,c=0,d=0;
    K operator+(K v) const {return {a+v.a,b+v.b,c+v.c,d+v.d};}
    K operator-(K v) const {return {a-v.a,b-v.b,c-v.c,d-v.d};}
    K operator*(I n) const {return {a*n,b*n,c*n,d*n};}
    K operator*(K v) const {
        return {a*v.a+3*b*v.b+2*c*v.c+6*d*v.d,
                a*v.b+b*v.a+2*c*v.d+2*d*v.c,
                a*v.c+c*v.a+3*b*v.d+3*d*v.b,
                a*v.d+d*v.a+b*v.c+c*v.b};
    }
    bool operator==(K v) const {return a==v.a && b==v.b && c==v.c && d==v.d;}
    bool operator<(K v) const {return (*this-v).sign()<0;}
    int sign() const {
        for (I h : {a,b,c,d}) assert(-100000000<=h && h<=100000000);
        // Fast rational enclosure, with absolute error at most |b|+|c|+|d|.
        I m=a*1000000000+b*1732050807+c*1414213562+d*2449489742;
        I e=abs(b)+abs(c)+abs(d);
        if (m>e) return 1;
        if (m< -e) return -1;
        int u=s3(a,b), v=s3(c,d);
        if (!u) return v;
        if (!v || u==v) return u;
        return u*s3(a*a+3*b*b-2*c*c-6*d*d,2*a*b-4*c*d);
    }
};

#ifdef PAIRED
constexpr int multiplicity=2;
#else
constexpr int multiplicity=1;
#endif
const K Z{}, area{6*48*48*multiplicity,3*48*48*multiplicity};
struct Pt {
    K x,y;
    Pt operator+(Pt v) const {return {x+v.x,y+v.y};}
    Pt operator-(Pt v) const {return {x-v.x,y-v.y};}
    bool operator==(Pt v) const {return x==v.x && y==v.y;}
};

K cross(Pt u, Pt v) {return u.x*v.y-u.y*v.x;}
K dot(Pt u, Pt v) {return u.x*v.x+u.y*v.y;}
int mod(int x) {return (x+96)%24;}
Pt dir[24];
void init() {
    K cos4[7]={{4},{0,0,1,1},{0,2},{0,0,2},{2},{0,0,-1,1},{}};
    auto cosine=[&](int t) {
        t=mod(t);
        if(t>12) t=24-t;
        return t<=6 ? cos4[t] : Z-cos4[12-t];
    };
    for(int j=0;j<24;j++) {
        dir[j]={cosine(j),cosine(j-6)};
        assert((dot(dir[j],dir[j])==K{16}));
    }
    for(auto it : {pair<I,I>{3,1732050807},{2,1414213562},{6,2449489742}}) {
        W a=it.first, b=it.second;
        assert(b*b < a*1000000000000000000LL && a*1000000000000000000LL < (b+1)*(b+1));
    }
}

struct Tile {
    int n,id;
    Pt v[16];
    int d[16],angle[16];
    K left,right,bot,top;
    void bounds() {
        left=right=v[0].x;
        bot=top=v[0].y;
        for(int i=1;i<n;i++) {
            left=min(left,v[i].x);
            right=max(right,v[i].x);
            bot=min(bot,v[i].y);
            top=max(top,v[i].y);
        }
    }
    void move(K dx,K dy) {
        for(int i=0;i<n;i++) v[i]=v[i]+Pt{dx,dy};
        left=left+dx;
        right=right+dx;
        bot=bot+dy;
        top=top+dy;
    }
    K twice_area() const {
        K a;
        for(int i=0;i<n;i++) a=a+cross(v[i],v[(i+1)%n]);
        return a;
    }
};

Tile orig[5];
int total;
K period;
// Input coordinates have scale 12. One rotation multiplies the scale by 4.
// In reverse order the edge following corner j was the previous edge.
Tile build(int id,int j,int sense,int ray) {
    auto &u=orig[id];
    Tile t{};
    t.id=id;
    t.n=u.n;
    int shift=sense==1 ? 0 : t.n-1, add=sense==1 ? 0 : 12;
    int rot=mod(ray-sense*(u.d[(j+shift)%t.n]+add));
    Pt w=dir[rot];
    for(int k=0;k<t.n;k++) {
        int h=(j+sense*k+t.n)%t.n;
        Pt z=u.v[h]-u.v[j];
        if(sense<0) z.y=Z-z.y;
        t.v[k]={w.x*z.x-w.y*z.y,w.x*z.y+w.y*z.x};
        t.d[k]=mod(rot+sense*(u.d[(h+shift)%t.n]+add));
        t.angle[k]=u.angle[h];
    }
    assert(t.d[0]==ray);
    t.bounds();
    return t;
}

// A partial packing often asks for the same oriented part many times.
int serial=0;
Tile orient(int id,int j,int sense,int ray) {
    static int valid[5][16][2][24];
    static Tile memo[5][16][2][24];
    auto &u=memo[id][j][sense==1][ray];
    auto &tag=valid[id][j][sense==1][ray];
    if (tag!=serial) {
        u=build(id,j,sense,ray);
        tag=serial;
    }
    return u;
}

bool separates(const Tile& a,const Tile& b) {
    for(int i=0;i<a.n;i++) {
        int j=0;
        while(j<b.n && cross(dir[a.d[i]],b.v[j]-a.v[i]).sign()<=0) j++;
        if(j==b.n) return true;
    }
    return false;
}

bool overlap(const Tile& a,const Tile& b) {
    if(!(a.left<b.right && b.left<a.right && a.bot<b.top && b.bot<a.top)) return false;
    return !separates(a,b) && !separates(b,a);
}

int sectors(int d,int n) {
    int m=(1<<n)-1;
    long long bits=(long long)m<<d;
    return int((bits & 0xffffff) | (bits>>24));
}

int occupied(Pt z,const Tile& u) {
    if(z.x<u.left || u.right<z.x || z.y<u.bot || u.top<z.y) return 0;
    for(int i=0;i<u.n;i++)
        if(z==u.v[i]) return sectors(u.d[i],u.angle[i]);
    for(int i=0;i<u.n;i++) {
        Pt a=z-u.v[i];
        if(cross(dir[u.d[i]],a)==Z && dot(a,u.v[(i+1)%u.n]-z).sign()>0)
            return sectors(u.d[i],12);
    }
    return 0;
}

#ifdef SHORT_PERIODS
constexpr int radius=3, cutoff=7;
#else
constexpr int radius=2, cutoff=12;
#endif
Tile placed[8][2*radius+1];
long long seeds=0, nodes=0, layers=0;

bool put(Tile &t,int depth) {
    if(t.bot<Z || area<period*t.top) return false;
    K x=t.left;
    while(x<Z) x=x+period;
    while(!(x<period)) x=x-period;
    t.move(x-t.left,Z);
    assert(t.right<period*(radius+1));
    Tile b=t;
    b.move(period,Z);
    if(overlap(t,b)) return false;
    for(int i=0;i<depth;i++)
        for(auto &u:placed[i])
            if(overlap(t,u)) return false;
    for(int j=0;j<2*radius+1;j++) {
        placed[depth][j]=t;
        placed[depth][j].move(period*(j-radius),Z);
    }
    return true;
}

bool gap(int depth,Pt& z,int& ray,int& width) {
    for(int i=0;i<depth;i++) {
        auto &t=placed[i][radius];
        for(int j=0;j<t.n;j++) {
            z=t.v[j];
            int m=0;
            if(z.y==Z) m|=sectors(12,12);
            if(z.y*period==area) m|=sectors(0,12);
            for(int h=0;h<depth;h++)
                for(auto &u:placed[h]) m|=occupied(z,u);
            for(ray=0;ray<24;ray++) {
                if((m>>ray)&1 || !((m>>mod(ray-1))&1)) continue;
                for(width=1;width<12;width++)
                    if((m>>mod(ray+width))&1) return true;
            }
        }
    }
    return false;
}

#ifdef PAIRED
#include "paired.h"
#else
// Optional second pass. Store the row, including the beginning of each
// independently translatable block. Coordinates have scale 48.
bool list_rows=false, recorded=false;
bool restart[5];
int row_index;
void component(K q) {cout<<' '<<q.a<<' '<<q.b<<' '<<q.c<<' '<<q.d;}
void record_row() {
    recorded=true;
    cout<<row_index;
    component(period);
    for(int i=0;i<total;i++) {
        auto &u=placed[i][radius];
        cout<<' '<<restart[i]<<' '<<u.id<<' '<<u.n;
        for(int k=0;k<u.n;k++) {
            component(u.v[k].x);
            component(u.v[k].y);
        }
    }
    cout<<'\n';
}

bool complete(int depth,int used) {
    nodes++;
    if(depth==total) {
        if(!list_rows) return true;
        record_row();
        return false;
    }
    Pt z;
    int ray,width;
    restart[depth]=!gap(depth,z,ray,width);
    if(restart[depth]) {
        // This check makes no assumption about the shape of a gap-free prefix.
        // If its area fills the bounding substrip, the rest can slide freely.
        layers++;
        K high,twice;
        for(int i=0;i<depth;i++) {
            auto &u=placed[i][radius];
            high=max(high,u.top);
            twice=twice+u.twice_area();
        }
        assert(twice==period*high*2);
        z={Z,high};
        ray=0;
        width=12;
    }
    for(int i=0;i<total;i++) if(!(used>>i&1))
        for(int j=0;j<orig[i].n;j++) if(orig[i].angle[j]<=width)
            for(int sense:{1,-1}) {
                Tile t=orient(i,j,sense,ray);
                t.move(z.x,z.y);
                if(put(t,depth) && complete(depth+1,used|(1<<i))) return true;
            }
    return false;
}

set<tuple<int,int,K>> starts;
void rim(int count,int maxcount,int next,int first,int edge,K p,K high,int angle_sum) {
    if(count && angle_sum<=12*count && !(p*5<K{cutoff*48}))
        starts.emplace(first,edge,p);
    if(count==maxcount) return;
    for(int i=next;i<total;i++) {
        auto& u=orig[i];
        for(int j=0;j<u.n;j++) {
            auto t=orient(i,j,1,0);
            assert(t.bot==Z && t.v[1].y==Z && Z<t.v[1].x);
            K q=p+t.v[1].x, h=max(high,t.top);
            if(area<q*h) continue;
            rim(count+1,maxcount,i+1,count?first:i,count?edge:j,q,h,
                angle_sum+u.angle[j]+u.angle[(j+1)%u.n]);
        }
    }
}
bool possible(int m) {
    starts.clear();
    rim(0,m/2,0,-1,-1,Z,Z,0);
    for(auto [id,j,p]:starts) {
        period=p;
        seeds++;
        Tile t=orient(id,j,1,0);
        if(put(t,0) && complete(1,1<<id)) return true;
    }
    return false;
}

#endif
int main(int argc,char **argv) {
#ifndef PAIRED
    if(argc==2 && string(argv[1])=="--rows") list_rows=true;
    else assert(argc==1);
#else
    (void)argv;
    assert(argc==1);
#endif
    init();
    int n;
    cin>>n;
    vector<Pt> vertices(n);
    for(auto &v:vertices) cin>>v.x.a>>v.x.b>>v.y.a>>v.y.b;
    int index,m,checked=0,found=0;
    while(cin>>index>>total>>m) {
        assert(total>=2 && total<=(multiplicity==1?5:4));
        K sum;
        for(int i=0;i<total;i++) {
            auto &u=orig[i];
            u.id=i;
            cin>>u.n;
            assert(3<=u.n && u.n<=16);
            for(int j=0;j<u.n;j++) {
                int k;
                cin>>k;
                u.v[j]=vertices.at(k);
            }
            for(int j=0;j<u.n;j++) cin>>u.d[j];
            for(int j=0;j<u.n;j++) {
                Pt side=u.v[(j+1)%u.n]-u.v[j];
                u.angle[j]=mod(u.d[(j+u.n-1)%u.n]+12-u.d[j]);
                assert(u.angle[j]>0 && u.angle[j]<12);
                assert(cross(dir[u.d[j]],side)==Z && Z<dot(dir[u.d[j]],side));
            }
            sum=sum+u.twice_area()*16;
        }
        assert(cin && sum*multiplicity==area*2);
        serial++;
        checked++;
#ifdef PAIRED
        if(paired(index,m)) found++;
#else
        row_index=index;
        recorded=false;
        if(possible(m)) {
            found++;
            cout<<index<<' '<<period.a<<' '<<period.b<<' '<<period.c<<' '<<period.d<<endl;
        } else if(recorded) found++;
#endif
    }
    assert(cin.eof());
    cerr<<"inputs "<<checked<<" feasible "<<found<<" seeds "<<seeds
        <<" nodes "<<nodes<<" recorded layers "<<layers<<endl;
}
