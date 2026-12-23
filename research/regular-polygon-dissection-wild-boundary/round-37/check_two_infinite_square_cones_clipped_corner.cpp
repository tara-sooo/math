// Two geometrically covering INFINITE 60-degree cones. Relabel a necessarily clipped corner z0 into infinite donor 1; slot 0 genuinely holds z0. Square circumradius one.
// Uses all six physical connected rim traces and zero actual opposite contacts. This is not a bare fractional test.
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
I cone(int i,V z){return R/2+min(E[(i+1)%3].dot(z),E[(i+2)%3].dot(z));}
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
    Lin H0[4],l,r, cap[2], west;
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
        V M=V{D,0}*e.rev(-1);west={-8555000-M.dot(w.Y0)+err,-M.dot(Yt),-M.dot(Yp),-M.dot(Yq)};
        I er=(3*dt+3*dp)*dt/D+4500;
#ifdef CLIP0
        for(int k=0;k<2;k++){
           V qp=k?X[i].rev(-1):X[i], qp0=U.rev(-1)*qp;
           I mul=i==1?1:-1, ht=3*R/2;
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
           if(i==1||i==0){int c=i==1?1:(nz[0]==2&&fr[0]==0?1:0);auto& h=f.cap[c];I M=h.maxat(x,f.c);if(M<0)return false;h.cut(x,M*D);}
           if(i==1){auto& h=f.west;I M=h.maxat(x,f.c);if(M<0)return false;h.cut(x,M*D);}
           if(i==2)for(int h0=0;h0<2;h0++)if(h0==1||fr[0]==0){auto& h=f.cap[h0];I M=h.maxat(x,f.c);if(M<0)return false;h.cut(x,M*D);}
       }
       for(int i=0;i<3;i++){
         int j=(i+1)%3;auto &f=F[i],&g=F[j];auto*x=B.p+3*i,*y=B.p+3*j;
         Lin &s=B.s[i]>0?f.r:f.l,&t=B.s[j]>0?g.l:g.r;
         I h=s.maxat(x,f.c),k=t.maxat(y,g.c),sl=min(diam,h)+min(diam,k)-L;
         if(sl<0)return false;s.cut(x,(sl+max(I(0),h-diam))*D);t.cut(y,(sl+max(I(0),k-diam))*D);
       }
       for(int k=1;k<=2;k++){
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
  // At each donor tip the complementary 300-degree part of an inscribed open disk is covered by the other cone; its convex hull contains the sqrt(3)/2 disk.
  for(int i=1;i<=2;i++){int j=3-i;I rho=max(I(0),hm(m[i].y)-m[i].e-pad);V z=m[j].g(m[i].y);if(cone(j,z)+m[i].e+m[j].e+3*pad<A*rho/D){st.h++;return false;}}
  // With actual zero opposite contacts every shortened source prefix is exclusive along its relative interior. Two different prefixes cannot cross properly.
  V ends[3][3];
  for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j){I d=max(I(0),L-min(diam,cap[j][i])-48);ends[i][j]=m[i].f(m[i].v+srcdir(i,j)*d);}
  for(int i=0;i<3;i++)for(int j=i+1;j<3;j++){I tol=m[i].e+m[j].e+3*pad;V x=m[j].g(m[i].y),y=m[i].g(m[j].y);
    for(int u=0;u<3;u++)if(u!=i){V n=E[3-i-u];I y0=n.dot(y)+R/2;if(abs(y0)<=tol)continue;V xe=m[j].g(ends[i][u]);
       for(int v=0;v<3;v++)if(v!=j){V nn=E[3-j-v];I x0=nn.dot(x)+R/2,x1=nn.dot(xe)+R/2;if(abs(x0)<=tol||(x0>0?x1:-x1)>=-tol)continue;
         I y1=n.dot(m[i].g(ends[j][v]))+R/2;if((y0>0?y1:-y1)<-tol){st.two++;return false;}}
    }
  }
  if(W>D/2)return true;
  // The only compulsory physical arms tested below are on the triangular source.
  int depth=W>D/25?1:W>D/44?2:W>D/70?3:4;
  // Each counted angular arc is nonempty. On a facet with neither endpoint counted it misses each ordinary point except possibly its own isolated apex. Closedness supplies the same allowed-label cover at that exceptional point.
  int vmasks[4]={},vc[4]={},bm[4]={};
  for(int n=0;n<4;n++)for(int i=0;i<3;i++){
    int span=(n-fr[i]+4)%4;if(span<nz[i])vmasks[n]|=1<<i;
  }
  auto own=[&](int i,V p){V z=m[i].g(p);I e=m[i].e+pad;return sm(z)>=-e&&!forced(0,z,e,i,m,depth);};
  for(int n=0;n<4;n++){
    int allow=vmasks[n];if(n==0)allow=1;
    for(int i=0;i<3;i++)if((allow>>i&1)&&own(i,Z4[n]))vc[n]|=1<<i;
    if(!vc[n]){st.two++;return false;}
  }
  for(int n=0;n<4;n++){
    int allow=vmasks[n]|vmasks[(n+1)%4], all=allow;V a=Z4[n],v=Z4[(n+1)%4]-a;
    for(int t=1;t<8;t++){V p=a+v*(D*t/8);int mask=0;
      for(int i=0;i<3;i++)if((allow>>i&1)&&own(i,p))mask|=1<<i;
      if(!mask){st.two++;return false;}all&=mask;
    }
    bm[n]=all;
  }
  bool layout=false;
  for(int a=0;a<3;a++)if(vc[0]>>a&1)for(int b=0;b<3;b++)if(vc[1]>>b&1)for(int c=0;c<3;c++)if(vc[2]>>c&1)for(int d=0;d<3;d++)if(vc[3]>>d&1){
    int u[4]={a,b,c,d};if(a==c||b==d)continue;bool ok=true;
    for(int n=0;n<4;n++){int i=u[n];if(i==u[(n+1)%4]&&!(bm[n]>>i&1)){ok=false;break;}}
    layout|=ok;
  }if(!layout){st.two++;return false;}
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
    if(a.tag==1){
      V p=m[1].g(a.z),q=m[2].g(a.z);
      fail=cone(1,p)<-m[1].e-2*pad&&cone(2,q)<-m[2].e-2*pad;
    }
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
  if(signs<0||signs>7||(code!=4&&code!=8&&code!=11)||commonTang<0||commonTang>2||otherTang<0||otherTang>2||part<0||part>=parts||parts>128)return 2;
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
  Stats st;
  // If the z0-oriented projection of C1 clips z0, its (15..75 deg) axis theta has 2 cos theta >= altitude, so v1<=-0.35.
  if(b.p[3].lo>-3500000){arrived=assigned=0;st.nodes=st.h=1;}else{b.p[3].hi=min(b.p[3].hi,I(-3500000));dfs(b,st,0);}printf("%d %d %d %d %d %d %lld %lld ",signs,code,commonTang,otherTang,part,parts,arrived,assigned);st.print();return st.live?1:0;
}
