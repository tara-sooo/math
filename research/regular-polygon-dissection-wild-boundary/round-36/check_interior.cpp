// Paired wing boxes for triangle versus hexagon. See interior.md.
// g++ -O3 -std=c++17 check_interior.cpp -o inside
// ./inside s j  with 0 <= s <= 3 and 0 <= j < parts[s]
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

// v = sqrt(3) tan(t/2). Only the ordinary mode is used here.
struct Shape {
    V U,B,Y;
    I plus,minus; // lengths on the two cone rays
    Shape(I t,I p,I q,int){
        U=tilt(t);
        I j=U.y, kp=A*U.x/D+j/2,km=A*U.x/D-j/2;
        I P=p*kp/D,Q=q*km/D;
        B={-P-Q,(P-Q-2*j)*D/(2*A)};
        Y=U*B;
        plus=(kp+p*j/D+Q)*D/A;
        minus=(km-q*j/D+P)*D/A;
    }
};
I rad(V z){
    I a=abs(z.x),b=abs(z.y);
    return (max(a,b)*100+min(a,b)*42)/100+2;
}

struct Motion {
    int s;
    V v,y,u;
    I e, delta, rem[2];
    V P[2],Q[2],T[2],rot;
    I err(int k,V h,V n)const{
        V R=k?(rot*h).rev(s):V{-h.y,h.x}*delta;
        return abs(n.dot(P[k]))+abs(n.dot(Q[k]))+abs(n.dot(T[k]+R))+rem[k];
    }
    V f(V z)const{return y+u*(z-v).rev(s);}
    V g(V z)const{return v+(u.rev(-1)*(z-y)).rev(s);}
    I fe(V)const{return e;}
    I ge(V)const{return e;}
};
// An affine upper bound, including a Taylor allowance.
struct Lin {
   I f,t,p,q;
   I maxat(const Range *r,const I *c)const{
       return (t*((t>0?r[0].hi:r[0].lo)-c[0])+p*((p>0?r[1].hi:r[1].lo)-c[1])+q*((q>0?r[2].hi:r[2].lo)-c[2]))/D+f+2;
   }
   void cut(Range *r,I m)const{
       if(t>0&&t*(r[0].hi-r[0].lo)>m)r[0].lo=r[0].hi-m/t+(t<0?1:-1);
       if(t<0&&-t*(r[0].hi-r[0].lo)>m)r[0].hi=r[0].lo-m/t+(t<0?1:-1);
       if(p>0&&p*(r[1].hi-r[1].lo)>m)r[1].lo=r[1].hi-m/p+(p<0?1:-1);
       if(p<0&&-p*(r[1].hi-r[1].lo)>m)r[1].hi=r[1].lo-m/p+(p<0?1:-1);
       if(q>0&&q*(r[2].hi-r[2].lo)>m)r[2].lo=r[2].hi-m/q+(q<0?1:-1);
       if(q<0&&-q*(r[2].hi-r[2].lo)>m)r[2].hi=r[2].lo-m/q+(q<0?1:-1);
   }
};
struct Bounds{
    Lin H[6],l,r;
    I c[3];
    void init(Range *d,int s){
        for(int j=0;j<3;j++)c[j]=d[j].mid();
        Shape z(c[0],c[1],c[2],0);
        auto U=z.U;
        I h=U.x,j=U.y;
        I t=c[0],p=c[1],q=c[2];
        I K=A*h/D+j/2,M=A*h/D-j/2,k=-A*j/D+h/2,m=-A*j/D-h/2;
        I b=4*A*D/(3*D+t*t/D);
        V Tp{-K,K*D/(2*A)},Tq{-M,-M*D/(2*A)};
        V T{-p*k/D-q*m/D,(p*k/D-q*m/D-2*h)*D/(2*A)};
        V Yt=(V{-z.Y.y,z.Y.x}+U*T)*b, Yp=U*Tp,Yq=U*Tq;
        I dt=d[0].w(), dp=d[1].w()+d[2].w();
        I err=(14*dt+3*dp)*dt/D+2500;
        for(int n=0;n<6;n++)H[n]={A-N[n].dot(z.Y)+err, -N[n].dot(Yt),-N[n].dot(Yp),-N[n].dot(Yq)};
        I er=(4*dt+2*dp)*dt/D+2500;
        l={z.plus+er,(k+p*h/D+q*m/D)*b/A,j*D/A,M*D/A};
        r={z.minus+er,(m-q*h/D+p*k/D)*b/A,K*D/A,-j*D/A};
        if(s<0)swap(l,r);
    }
};
bool reduce_box(Box &B){
    Bounds F[3];for(int i=0;i<3;i++)F[i].init(B.p+3*i,B.s[i]);
    for(int rep=0;rep<4;rep++){
      // Cyclic choice of a smallest tilt in either constant-sign case.
      if(B.s[0]==B.s[2]){
          for(int k:{3,6}){
              B.p[0].hi=min(B.p[0].hi,B.p[k].hi);
              B.p[k].lo=max(B.p[0].lo,B.p[k].lo);
              if(B.p[0].hi<B.p[0].lo)return false;
          }
      }
      for(int i=0;i<3;i++){
        Range *X=B.p+3*i;
        Bounds &f=F[i];
        for(auto&h:f.H){
           I m=h.maxat(X,f.c);if(m<0)return false;
           h.cut(X,m*D);
        }
        int j=(i+1)%3;
        Bounds &g=F[j];Range *Y=B.p+3*j;
        if(X[1].hi+Y[2].hi<D)return false;
        X[1].lo=max(X[1].lo,D-Y[2].hi);
        Y[2].lo=max(Y[2].lo,D-X[1].hi);
        I x=f.r.maxat(X,f.c),y=g.l.maxat(Y,g.c);
        I slack=min(2*D,x)+min(2*D,y)-L;
        if(slack<0)return false;
        f.r.cut(X,(slack+max(I(0),x-2*D))*D);
        g.l.cut(Y,(slack+max(I(0),y-2*D))*D);
      }
    }
    return true;
}
void build(int i,Box &B,Motion &m){
    Range *c=B.p+i*3;
    Shape z(c[0].mid(),c[1].mid(),c[2].mid(),0);
    m.s=B.s[i]; m.v=E[i]*R;m.y=E[i]*z.Y;m.u=E[i]*z.U*E[i].rev(-m.s)*(-D);
    I p=c[1].mid(),q=c[2].mid(),h=z.U.x,j=z.U.y;
    I K=A*h/D+j/2,M=A*h/D-j/2,k=-A*j/D+h/2,n=-A*j/D-h/2;
    I a=c[1].w(), b=c[2].w(),dt=c[0].w()*116/100+2;
    V P=V{-K,K*D/(2*A)}*a,Q=V{-M,-M*D/(2*A)}*b;
    V T=V{-p*k/D-q*n/D,(p*k/D-q*n/D-2*h)*D/(2*A)}*dt;
    V U=E[i]*z.U;
    m.P[0]=U*P;m.Q[0]=U*Q;m.T[0]=U*T;
    m.P[1]=E[i]*P.rev(m.s);m.Q[1]=E[i]*Q.rev(m.s);m.T[1]=E[i]*T.rev(m.s);
    m.rot=E[i].rev(m.s)*V{U.y,U.x}*dt;m.delta=dt;
    m.rem[0]=(10*dt+3*(a+b))*dt/D+2;
    m.rem[1]=(3*dt+2*(a+b))*dt/D+2;
    m.e=dt+max(rad(P+Q),rad(P-Q))+rad(T)+m.rem[1]+300;
}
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
    I nodes=0, h=0, one=0,two=0,live=0;
    int depth=0;
    void print()const{
        printf("%lld %lld %lld %lld %lld %d\n",
            (long long)nodes,(long long)h,
            (long long)one,(long long)two,(long long)live,depth);
        fflush(stdout);
    }
};

// Pick one outward support normal. Its actual inequality is tested below.
V worst(int tag,V x){
    if(tag==0){
        if(x.x<=-x.x/2-A*abs(x.y)/D)return {-D,0};
        return {D/2,x.y>=0?A:-A};
    }
    if(abs(x.x)/2>=A*abs(x.y)/D)return {x.x>=0?D:-D,0};
    return {x.x>=0?D/2:-D/2,x.y>=0?A:-A};
}
bool kill(int tag,V z,const Motion m[],Stats &st){
    int forced=0,opts=0;
    for(int i=0;i<3;i++){
        const auto& a=m[i];
        V x=tag?a.g(z):a.f(z);
        I gap=tag?sm(x):hm(x);
        if(gap < -a.e-pad)continue;
        opts++;
        if(gap<=pad)continue;
        V h=tag?z:x;
        bool unique=true;
        for(int j=0;j<3;j++)if(i!=j){
            const auto& b=m[j];
            V w=tag?b.f(x):b.g(x);
            I k=tag?hm(w):sm(w);
            if(k+a.e+b.e<-pad)continue;
            if(k>=-pad){unique=false;break;}
            V n=worst(tag,w);
            V l=tag?(b.u.rev(-1)*n).rev(b.s):b.u*n.rev(b.s);
            I y=tag?A:R/2;
            I err=a.err(tag,h,l)+b.err(1-tag,tag?w:x,n)+b.delta*a.e/D;
            if(n.dot(w)<=y+err+pad){unique=false;break;}
        }
        if(!unique)continue;
        if(gap<=a.e+pad){
            for(int b=0;b<(tag?3:6);b++){
                V n=tag?E[b]*(-D):N[b];
                I q=tag?R/2:A;
                if(q-n.dot(x)<=a.err(tag,h,n)+pad){unique=false;break;}
            }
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

long long visited,owned;
int part,parts;
bool valid(Box& B,Stats &st,int d){
    if((d<30||d%3==0)&&!reduce_box(B)){st.h++;return false;}
    if(d<23)return true;
    Motion m[3]; I W=0;
    for(int i=0;i<3;i++){build(i,B,m[i]);W=max(W,m[i].e);}
    if(W>D/3)return true;
    size_t cap=W>D/7?14:W>D/10?30:W>D/16?54:W>D/22?110:W>D/30?460:W>D/50?2200:probes.size();
    for(size_t p=0;p<min(probes.size(),cap);p++){
        if(kill(probes[p].tag,probes[p].z,m,st)){
            if(p)swap(probes[p],probes[p/4]);
            return false;
        }
    }
    if(W<D/28){
        int deep=W>D/35?1:W>D/48?2:3;
        for(size_t p=0;p<min(probes.size(),cap);p++){
            if(blocked(probes[p].tag,probes[p].z,m,deep)){st.two++;return false;}
        }
    }
    return true;
}
void search(Box B,Stats &st,int d,int stop){
    if(d==18){
        if(visited++%parts!=part)return;
        owned++;
    }
    st.depth=max(st.depth,d);st.nodes++;
    if(!valid(B,st,d))return;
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
}
int main(int argc,char**argv){
    if(argc!=3)return 2;
    init();
    int signs=stoi(argv[1]); part=stoi(argv[2]);
    if(signs<0||signs>3)return 2;
    const int partition[4]={2,3,2,1};
    parts=partition[signs];
    if(part<0||part>=parts)return 2;
    Stats st;
    Box B={};
    for(int i=0;i<3;i++){
        B.s[i]=i<signs?-1:1;
        B.p[3*i]={-D,D};B.p[3*i+1]=B.p[3*i+2]={0,D};
    }
    search(B,st,0,70);
    printf("%d %d %lld %lld ",signs,part,visited,owned);st.print();
    return st.live==0?0:1;
}
