// Triangle versus square, including boundary apices; normalized circumradius one.
#define CLIP0 1
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <cstdlib>
#include <string>
using namespace std;
using I=int64_t;
constexpr I D=10000000, A=8660254, R=12408065, L=21491398;
constexpr I pad=8500;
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
constexpr I H=7071068,diam=20000000; constexpr V N[4]={{H,H},{-H,H},{-H,-H},{H,-H}}; constexpr V Z4[4]={{D,0},{0,D},{-D,0},{0,-D}};
V E5[3]; int nz[3], fr[3], TF[3]={-1,-1,-1}; I vm[3]; V X[3],Y[3];
V tilt(I v){
    I d=3*D+v*v/D;
    return {(3*D-v*v/D)*D/d,4*A*v/d};
}
I hm(V z){return H-(H*(abs(z.x)+abs(z.y)))/D;}
I sm(V z){return R/2+min(z.x,-z.x/2-A*abs(z.y)/D);}
struct Range {
    I lo,hi;
    I mid()const{return (lo+hi)/2;}
    I w()const{return (hi-lo+1)/2;}
};
struct Box {Range p[9]; int s[3];};
struct Sample{
    V B;
    I l,r;
    Sample(V a,V b){
        V x=a-b;
        I c=x.x*D/(2*A);
        l=x.y+c; r=x.y-c;
        B=a-V{A,D/2}*l;
    }
};
V turn(V x){return {-x.y,x.x};}
struct Shape {
    V U,Y0;
    Sample z,t,p,q;
    Shape(int i,I v,I a,I b):
      U(tilt(v)),
      z(U.rev(-1)*(X[i]+Y[i]*a),U.rev(-1)*(X[i]+Y[i]*b).rev(-1)),
      t((turn(U).rev(-1))*(X[i]+Y[i]*a),(turn(U).rev(-1))*(X[i]+Y[i]*b).rev(-1)),
      p(U.rev(-1)*Y[i],V{}),q(V{},U.rev(-1)*Y[i].rev(-1)){
        Y0=U*z.B;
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
#ifndef SIMPLE
    I ge(V)const{return e;}
    I fe(V)const{return e;}
#endif
    I err(int k,V h,V n)const{
        V R=k?(rot*h).rev(s):V{-h.y,h.x}*delta;
        return abs(n.dot(P[k]))+abs(n.dot(Q[k]))+abs(n.dot(T[k]+R))+rem[k];
    }
    V f(V z)const{return y+u*(z-v).rev(s);}
    V g(V z)const{return v+(u.rev(-1)*(z-y)).rev(s);}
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
    Lin H0[4],l,r, cap[2];
    I c[3];
    void init(Range *d,int i){
        for(int j=0;j<3;j++)c[j]=d[j].mid();
        Shape w(i,c[0],c[1],c[2]);
        auto U=w.U;
        I b=4*A*D/(3*D+c[0]*c[0]/D);
        V Yt=(turn(w.Y0)+U*w.t.B)*b, Yp=U*w.p.B,Yq=U*w.q.B;
        I dt=d[0].w(), dp=d[1].w()+d[2].w();
        I err=(9*dt+5*dp)*dt/D+4500;
        V e=E5[i];
        for(int n=0;n<4;n++){
            V m=N[n]*e.rev(-1);
            H0[n]={H-m.dot(w.Y0)+err, -m.dot(Yt),-m.dot(Yp),-m.dot(Yq)};
        }
        I er=(3*dt+3*dp)*dt/D+4500;
#ifdef CLIP0
        for(int k=0;k<2;k++){
           V qp=k?X[i].rev(-1):X[i], qp0=U.rev(-1)*qp;
           I mul=i==0?1:-1, ht=3*R/2;
           cap[k]={mul*(qp0.x-w.z.B.x-ht)+(4*dt+3*dp)*dt/D+5000, mul*(qp0.y-w.t.B.x)*b/D,
                   -mul*w.p.B.x,-mul*w.q.B.x};
        }
#endif
        l={w.z.l+er,w.t.l*b/D,w.p.l,w.q.l};
        r={w.z.r+er,w.t.r*b/D,w.p.r,w.q.r};
    }
};
void build(int i,Box &B,Motion &m){
    Range *c=B.p+i*3;
    Shape z(i,c[0].mid(),c[1].mid(),c[2].mid());
    m.s=B.s[i]; m.v=E[i]*R;m.y=E5[i]*z.Y0;m.u=E5[i]*z.U*E[i].rev(-m.s)*(-D);
    I a=c[1].w(), b=c[2].w(),dt=c[0].w()*116/100+2;
    V P=z.p.B*a,Q=z.q.B*b,T=z.t.B*dt;
    V U=E5[i]*z.U;
    m.P[0]=U*P;m.Q[0]=U*Q;m.T[0]=U*T;
    m.P[1]=E[i]*P.rev(m.s);m.Q[1]=E[i]*Q.rev(m.s);m.T[1]=E[i]*T.rev(m.s);
    m.rot=E[i].rev(m.s)*V{U.y,U.x}*dt;m.delta=dt;
    m.rem[0]=(6*dt+4*(a+b))*dt/D+2;
    m.rem[1]=(2*dt+2*(a+b))*dt/D+2;
    m.e=dt+max(rad(P+Q),rad(P-Q))+rad(T)+m.rem[1]+600;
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

int commonTang,otherTang, part,parts; long long arrived,assigned;
bool reduce(Box& B){
    Bounds F[3];
    for(int i=0;i<=2;i++)F[i].init(B.p+3*i,i);
    for(int r=0;r<4;r++){
       if(nz[0]==0){auto &u=B.p[1],&v=B.p[2];if(u.hi+v.hi<D)return false;u.lo=max(u.lo,D-v.hi);v.lo=max(v.lo,D-u.hi);}
       for(int i=0;i<=2;i++){
           auto *x=B.p+3*i;auto& f=F[i];
           for(auto& h:f.H0){I M=h.maxat(x,f.c); if(M<0)return false;h.cut(x,M*D);}
           if(i!=0)for(auto& h:f.cap){I M=h.maxat(x,f.c); if(M<0)return false;h.cut(x,M*D);}
       }
       for(int i=0;i<3;i++){
         int j=(i+1)%3;auto &f=F[i],&g=F[j];auto*x=B.p+3*i,*y=B.p+3*j;
         Lin &s=B.s[i]>0?f.r:f.l,&t=B.s[j]>0?g.l:g.r;
         I h=s.maxat(x,f.c),k=t.maxat(y,g.c),sl=min(diam,h)+min(diam,k)-L;
         if(sl<0)return false;s.cut(x,(sl+max(I(0),h-diam))*D);t.cut(y,(sl+max(I(0),k-diam))*D);
       }
       for(int k=2;k<=2;k++){
           int i=k,j=3-k; // donor i upper fraction and donor j lower fraction
           auto *x=B.p+3*i,*y=B.p+3*j; I u=x[1].hi,v=y[2].hi;
           bool ut=(i==1?commonTang:otherTang)==1,vl=(j==1?commonTang:otherTang)==2;
           if(ut)u=max(u,F[i].l.maxat(x,F[i].c)*D/14142134+3);
           if(vl)v=max(v,F[j].r.maxat(y,F[j].c)*D/14142134+3);
           if(u+v<D)return false;
           if(!ut)x[1].lo=max(x[1].lo,D-v);
           if(!vl)y[2].lo=max(y[2].lo,D-u);
       }
    }
    return true;
}
V srcdir(int i,int j){V z=E[j]-E[i];return {z.x*D/(2*A),z.y*D/(2*A)};}
bool localbad(int tag,V z,const Motion m[],int depth){
  for(int i=0;i<3;i++){
     V w=tag?m[i].g(z):m[i].f(z); I e=m[i].e+pad;
     if((tag?sm(w):hm(w)) < -e)continue;
     if(!forced(1-tag,w,e,i,m,depth))return false;
  }
  return true;
}
bool valid(Box &b,Stats& st,int dep){
  if(!reduce(b)){st.h++;return false;}
  Motion m[3];I W=0;for(int i=0;i<3;i++){build(i,b,m[i]);W=max(W,m[i].e);}
  I cap[3][3]={};
  for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j){
    V d=m[i].u*srcdir(i,j).rev(m[i].s);I inner=diam;
    for(V n:N){I v=n.dot(d);I num=H-n.dot(m[i].y)+m[i].e+pad;
       // if the actual endpoint is inside the square, nominal forward displacement <= e
       if(v>20 && num*D<v*inner)inner=num*D/v+8;
    }
    cap[i][j]=max(I(0),inner);
  }
  for(int i=0;i<3;i++)for(int j=0;j<i;j++)if(cap[i][j]+cap[j][i]+16<L){st.h++;return false;}
  if(W>D/2)return true;
  // The slot labelled 0 owns a positive arc inside target edge E1.
  // E1 has a cyclic label assignment 1*0*2*; E3 has 2*1*. Sample
  // both in edge order, allowing empty sampled blocks and actual shared points.
  if(W<D/7){
    const int seq[2][3]={{1,0,2},{2,1,-1}};
    for(int side=0;side<2;side++){int edge=side?3:1,last=0,ng=side?2:3;
      for(int t=1;t<16;t++){V p=Z4[edge]+(Z4[(edge+1)%4]-Z4[edge])*(D*t/16);
        while(last<ng){int i=seq[side][last];V z=m[i].g(p); I e=m[i].e+pad;
          if(sm(z)>=-e&&!forced(0,z,e,i,m,W>D/19?1:2))break;last++;}
        if(last==ng){st.two++;return false;}
      }
    }
    V a=m[0].g(Z4[1]),b=m[0].g(Z4[2]);Range tset{0,D};
    for(V n:E){I f=R/2+n.dot(a)+m[0].e+2*pad,g=R/2+n.dot(b)+m[0].e+2*pad;
       if(f<0&&g<0){st.h++;return false;}
       if(f<0)tset.lo=max(tset.lo,(-f)*D/(g-f)-2);
       if(g<0)tset.hi=min(tset.hi,f*D/(f-g)+2);
    }
    if(tset.lo>tset.hi){st.h++;return false;}
  }
  // Intrinsic triangular forced source arms and the two full *opposite* target bars.
  int depth=W>D/25?1:W>D/44?2:W>D/70?3:4;
  for(int i=1;i<=2;i++){
     V A0=Z4[fr[i]],v=Z4[(fr[i]+1)%4]-A0;
     for(int t=0;t<=8;t++){
      V q=A0+v*(D*t/8); V z=m[i].g(q);I e=m[i].e+pad;
      if(sm(z)<-e||forced(0,z,e,i,m,depth)){st.two++;return false;}
     }
  }
  if(W<D/8){ // every true target rim point is in one of the two primary labels
    for(int k:{3})for(int t=1;t<10;t++){V p=Z4[k]+(Z4[(k+1)%4]-Z4[k])*(D*t/10);
      bool possible=false;for(int i=1;i<=2;i++){V z=m[i].g(p);I e=m[i].e+pad;
        if(sm(z)>=-e&&!forced(0,z,e,i,m,depth)){possible=true;break;}}
      if(!possible){st.two++;return false;}
    }
  }
  for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j){
     I d=max(I(0),L-min(diam,cap[j][i])-40); V n=srcdir(i,j);
     for(int t=0;t<=4;t++){
         V q=m[i].v+n*(d*t/4),w=m[i].f(q);
         if(hm(w)<-m[i].e-pad||forced(1,w,m[i].e+pad,i,m,depth)){st.two++;return false;}
     }
  }
  if(W>D/4)return true;
  size_t lim=W>D/9?35:W>D/16?100:W>D/25?300:W>D/50?1300:probes.size();
  for(size_t k=0;k<min(lim,probes.size());k++){
    auto a=probes[k]; bool fail=false;

    if(fail||localbad(a.tag,a.z,m,depth)){
       st.two++;if(k)swap(probes[k],probes[k/3]);return false;
    }
  }
  return true;
}
void dfs(Box b,Stats& s,int d){
   if(d==7){if(arrived++%parts!=part)return;assigned++;}
   s.depth=max(s.depth,d);s.nodes++;
   if(!valid(b,s,d))return;
   if(d>=88){s.live++;s.print();for(int l=0;l<9;l++)printf("%lld %lld ",(long long)b.p[l].lo,(long long)b.p[l].hi);puts("");exit(1);}
   I length=-1;int sdim=3;
   for(int k=0;k<9;k++){I w=b.p[k].w()*(k%3==0?2:1);if(w>length){length=w;sdim=k;}}
   if(length<=2){s.live++;return;}
   auto o=b.p[sdim];b.p[sdim].hi=o.mid();dfs(b,s,d+1);
   b.p[sdim]={o.mid(),o.hi};dfs(b,s,d+1);
}
int main(int argc,char**argv){
  if(argc!=7)return 2;
  int signs=atoi(argv[1]),code=atoi(argv[2]);commonTang=atoi(argv[3]);otherTang=atoi(argv[4]);
  part=atoi(argv[5]);parts=atoi(argv[6]);
  if(signs<0||signs>7||(code!=1&&code!=5&&code!=6&&code!=8&&code!=9&&code!=10)||commonTang<0||commonTang>2||otherTang<0||otherTang>2||part<0||part>=parts||parts>128)return 2;
  Box b={};for(int i=0;i<3;i++)b.s[i]=signs>>i&1?-1:1;
  init();for(int i=0;i<=2;i++){
       int c=i==0?code:i==1?8:10,k=c%4,n=c/4;fr[i]=k;nz[i]=n; E5[i]=n==1?Z4[k]:N[k];
       if(n==0){X[i]={H,-H};Y[i]={0,2*H};vm[i]=10000001;}
       if(n==2){X[i]={H,H};Y[i]={-2*H,0};vm[i]=4641018;}
       if(n==1){X[i]={D,0};Y[i]={-D,D};vm[i]=13290495;}
       b.p[3*i]={-vm[i],vm[i]};b.p[3*i+1]=b.p[3*i+2]={0,D};
  }
  for(int i=1;i<=2;i++){int t=i==1?commonTang:otherTang;
    if(t==1){b.p[3*i]={-vm[i],-vm[i]+4};b.p[3*i+1]={0,0};}
    if(t==2){b.p[3*i]={vm[i]-4,vm[i]};b.p[3*i+2]={0,0};}
  }
  Stats st;dfs(b,st,0);printf("%d %d %d %d %d %d %lld %lld ",signs,code,commonTang,otherTang,part,parts,arrived,assigned);st.print();return st.live?1:0;
}
