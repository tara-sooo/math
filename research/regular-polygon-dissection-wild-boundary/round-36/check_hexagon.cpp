// Integer box proof for the triangle and the hexagon. See hexagon.md.
// g++ -std=c++17 -O3 check_hexagon.cpp -o check
// ./check double j   (j=0..3)  or  ./check tangent signs  (signs=0..7)
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <cstdlib>
#include <string>
using namespace std;
using I=int64_t;
constexpr I D=10000000, A=8660254, R=14142135, L=24494897;
constexpr I pad=5000;
struct V {
    I x,y;
    V operator+(V b)const{return {x+b.x,y+b.y};}
    V operator-(V b)const{return {x-b.x,y-b.y};}
    V operator*(V b)const{return {(x*b.x-y*b.y)/D,(x*b.y+y*b.x)/D};}
    V operator*(I b)const{return {x*b/D,y*b/D};}
    V rev(int s)const{return {x,y*s};}
    I dot(V b)const{return (x*b.x+y*b.y)/D;}
    I norm()const{return (abs(x)+abs(y));}
};
constexpr V E[3]={{D,0},{-D/2,A},{-D/2,-A}};
constexpr V H[6]={{A,D/2},{0,D},{-A,D/2},{-A,-D/2},{0,-D},{A,-D/2}};
constexpr V N[6]={{D,0},{D/2,A},{-D/2,A},{-D,0},{-D/2,-A},{D/2,-A}};
V tilt(I v){
    I d=3*D+v*v/D;
    return {(3*D-v*v/D)*D/d,4*A*v/d};
}
I hm(V z){return A-max(abs(z.x),abs(z.x)/2+A*abs(z.y)/D);}
I sm(V z){return R/2+min(z.x,-z.x/2-A*abs(z.y)/D);}
struct Range {
    I lo,hi;
    I mid()const{return (lo+hi)/2;}
    I w()const{return (hi-lo+1)/2;}
};
struct Box {
    Range p[9];
    int s[3],b[3];
};
constexpr Range zero={0,0}, full={0,D}, alpha={-4650000,4650000};
constexpr Range aligned[3]={{-4641017,-4641016},zero,{4641016,4641017}};

// v = sqrt(3) tan(t/2). mode +/-1 denotes a ray along a supporting side.
struct Shape {
    V U,B,Y;
    I plus,minus; // lengths on the two cone rays
    Shape(I t,I p,I q,int mode){
        U=tilt(t);
        I j=U.y, kp=A*U.x/D+j/2,km=A*U.x/D-j/2;
        I P=p*kp/D,Q=q*km/D;
        B={-P-Q,(P-Q-2*j)*D/(2*A)};
        Y=U*B;
        plus=(kp+p*j/D+Q)*D/A;
        minus=(km-q*j/D+P)*D/A;
        if(mode>0)minus=p;
        if(mode<0)plus=q;
    }
};
I rad(V z){
    I a=abs(z.x),b=abs(z.y);
    return (max(a,b)*100+min(a,b)*42)/100+2;
}
struct Motion {
    int s;
    V v,y,u; // source tip, target apex, multiplier after optional conjugation
    I e,w=0,l=0,r=0;
    V f(V z)const{return y+u*(z-v).rev(s);}
    V g(V z)const{return v+(u.rev(-1)*(z-y)).rev(s);}
    I fe(V z)const{return e+(w ? w*min(3*D,(z-v).norm())/D : 0);}
    I ge(V z)const{return e+(w ? w*min(2*D,(z-y).norm())/D : 0);}
    void unpaired(int i,const Box &B){
        s=B.s[i];v=E[i]*R;
        auto *c=B.p+3*i;
        w=116*c[0].w()/100+2;
        V t=tilt(c[0].mid());
        if(B.b[i]>=0){
            y=H[B.b[i]];e=0;
            u=y*t*E[i].rev(-s);
        }else{
            y={c[1].mid(),c[2].mid()}; e=c[1].w()+c[2].w();
            u=N[-1-B.b[i]]*t*E[i].rev(-s);
        }
    }
    I reach(int i,int j)const{
        V dir=(E[j]-E[i])*5773502;
        V h=u*dir.rev(s);
        I out=2*D;
        for(V n:N){
            I l=A-n.dot(y)+e+pad;
            I d=n.dot(h)-w-pad;
            if(d>0)out=min(out,l*D/d);
        }
        return out;
    }
    bool paired(int i,const Box &box){
        s=box.s[i];v=E[i]*R;
        int mode=box.b[i];
        auto *c=box.p+3*i;
        I delta=116*c[0].w()/100+2;
        I gap=delta*delta/D+2;
        Shape h(c[0].mid(),c[1].mid(),c[2].mid(),mode);
        y=E[i]*h.Y;
        u=E[i]*h.U*E[i].rev(-s)*(-D);
        e=0;l=r=-10*D;
        I clear[6];
        for(I &a:clear)a=-10*D;
        for(int k=0;k<8;k++){
            Shape m(k&1?c[0].hi:c[0].lo,k&2?c[1].hi:c[1].lo,k&4?c[2].hi:c[2].lo,mode);
            for(int b=0;b<6;b++)clear[b]=max(clear[b],A-N[b].dot(m.Y));
            e=max(e,rad(m.B-h.B));
            l=max(l,m.plus);
            r=max(r,m.minus);
        }
        for(I a:clear)if(a+10*gap+pad<0)return false;
        e+=3*gap+delta;
        l=min(2*D,l+2*gap+pad);
        r=min(2*D,r+2*gap+pad);
        if(s<0)swap(l,r);
        return min(l,r)>=L-2*D-pad;
    }
};
struct Probe {V z; int tag;};
vector<Probe> probes;
void init(){
    for(int n:{4,9,19,39,79}){
        for(int x=-n;x*2<=3*n;x++)for(int y=-n;y<=n;y++){
            V z={x*D/n,y*D/n};
            if(sm(z)>pad)probes.push_back({z,0});
            if(hm(z)>pad)probes.push_back({z,1});
        }
    }
}
struct Stats {
    I nodes=0, h=0, s=0, t=0, one=0,two=0,live=0;
    int depth=0;
    void print()const{
        printf("%lld %lld %lld %lld %lld %lld %lld %d\n",
            (long long)nodes,(long long)h,(long long)s,(long long)t,
            (long long)one,(long long)two,(long long)live,depth);
        fflush(stdout);
    }
};
bool kill(int tag,V z,const Motion m[],Stats &st){
    int forced=0,opts=0;
    for(int i=0;i<3;i++){
        const auto& a=m[i];
        V x=tag?a.g(z):a.f(z);
        I e=tag?a.ge(z):a.fe(z);
        I gap=tag?sm(x):hm(x);
        if(gap < -e-pad)continue;
        opts++;
        if(gap<=e+pad)continue;
        bool unique=true;
        for(int j=0;j<3;j++)if(j!=i){
            const auto& b=m[j];
            I k=tag?hm(b.f(x)):sm(b.g(x));
            if(k+e+(tag?b.fe(x):b.ge(x))>=-pad){unique=false;break;}
        }
        if(unique&&++forced==2){st.two++;return true;}
    }
    if(!opts){st.one++;return true;}
    return false;
}
// A legal arrival via 'skip' cannot coexist with a compulsory different
// departure. Bounds may use the assumption that the arrival lies in its host.
bool forced(int tag,V z,I dz,int skip,const Motion m[],int depth){
    for(int i=0;i<3;i++)if(i!=skip){
        auto& a=m[i];
        V x=tag?a.g(z):a.f(z);
        I dx=dz+(tag?a.ge(z):a.fe(z))+pad;
        if((tag?sm(x):hm(x))<=dx)continue;
        bool all=true;
        for(int j=0;j<3;j++)if(i!=j){
            auto& b=m[j];
            V w=tag?b.f(x):b.g(x);
            I dw=dx+(tag?b.fe(x):b.ge(x))+pad;
            if((tag?hm(w):sm(w)) < -dw)continue;
            if(depth>1&&forced(tag,w,dw,j,m,depth-1))continue;
            all=false;break;
        }
        if(all)return true;
    }
    return false;
}
bool blocked(int tag,V z,const Motion m[],int depth){
    for(int i=0;i<3;i++){
        auto& a=m[i];
        V w=tag?a.g(z):a.f(z);
        I dw=(tag?a.ge(z):a.fe(z))+pad;
        if((tag?sm(w):hm(w)) < -dw)continue;
        if(!forced(1-tag,w,dw,i,m,depth))return false;
    }
    return true;
}
bool both;
bool valid(Box& B,Stats &st){
    Motion m[3];
    I W=0;
    if(both){
        for(int i=0;i<3;i++){
            m[i].unpaired(i,B);
            if(hm(m[i].y)+m[i].e < -pad){st.h++;return false;}
            W=max(W,m[i].e+2*m[i].w);
        }
        for(int i=0;i<3;i++){
            int j=(i+1)%3;
            if(m[i].reach(i,j)+m[j].reach(j,i)<L-pad){st.s++;return false;}
        }
        for(int k=0;k<6;k++){
            bool ok=false;
            int cnt=0;
            for(int i=0;i<3;i++)cnt+=B.b[i]==k;
            for(int i=0;i<3;i++)if(B.b[i]!=k||cnt>=2){
                if(sm(m[i].g(H[k]))+m[i].ge(H[k])>=-pad){ok=true;break;}
            }
            if(!ok){st.t++;return false;}
        }
    }else{
        for(int i=0;i<3;i++){
            int j=(i+1)%3;
            I p=B.p[3*i+(B.b[i]<0?2:1)].hi;
            I q=B.p[3*j+(B.b[j]>0?1:2)].hi;
            if(p+q<D){st.t++;return false;}
        }
        for(int i=0;i<3;i++){
            if(!m[i].paired(i,B)){st.h++;return false;}
            W=max(W,m[i].e);
        }
        for(int i=0;i<3;i++){
            int j=(i+1)%3;
            if(m[i].r+m[j].l<L-pad){st.s++;return false;}
        }
    }
    if(W>D/4)return true;
    // Only strict violations delete a box. Limits on probes are heuristics.
    size_t cap=W>D/8?48:W>D/14?96:W>D/24?310:W>D/40?1550:W>D/70?6400:probes.size();
    for(size_t p=0;p<min(probes.size(),cap);p++){
        if(kill(probes[p].tag,probes[p].z,m,st)){
            if(p)swap(probes[p],probes[p/4]);
            return false;
        }
    }
    if(W<D/22){
        int deep=W>D/24?1:W>D/48?2:3;
        for(size_t p=0;p<min(probes.size(),cap);p++){
            if(blocked(probes[p].tag,probes[p].z,m,deep)){st.two++;return false;}
        }
    }
    return true;
}
void search(Box& B,Stats &st,int d,int stop){
    st.depth=max(st.depth,d);st.nodes++;
    if(!valid(B,st))return;
    if(d>=stop){st.live++;return;}
    int k=0;I best=-1;
    for(int i=0;i<9;i++){
        I width=B.p[i].w()*(i%3==0?2:1);
        if(width>best){best=width;k=i;}
    }
    Range old=B.p[k];
    if(best<=2){st.live++;return;}
    B.p[k].hi=old.mid();search(B,st,d+1,stop);
    B.p[k]={old.mid(),old.hi};search(B,st,d+1,stop);
    B.p[k]=old;
}
int main(int argc,char**argv){
    if(argc!=3)return 2;
    init();
    both=string(argv[1])=="double";
    int n=stoi(argv[2]);
    Stats st;
    if(both){
        if(n<0||n>3)return 2;
        for(Range a:aligned)for(Range b:aligned)
        for(int j=0;j<6;j++)for(int signs=0;signs<8;signs++){
            Box B={{a,zero,zero,b,zero,zero,alpha,{-A-1,A+1},{-D,D}},
                   {},{0,n,-1-j}};
            for(int i=0;i<3;i++)B.s[i]=(signs>>i&1)?-1:1;
            search(B,st,0,32);
        }
    }else{
        if(string(argv[1])!="tangent"||n<0||n>7)return 2;
        for(int b=-1;b<=1;b++)for(int j=-1;j<=1;j++){
            Box B={{}, {},{1,b,j}};
            for(int i=0;i<3;i++){
                B.s[i]=(n>>i&1)?-1:1;
                auto *c=B.p+3*i;
                int t=B.b[i];
                c[0]=t?Range{D*t,D*t}:Range{-D,D};
                c[1]=t<0?zero:full;
                c[2]=t>0?zero:full;
            }
            B.p[1].lo=4490000;
            search(B,st,0,52);
        }
    }
    printf("%s %d ",argv[1],n);
    st.print();
    return st.live==0?0:1;
}
