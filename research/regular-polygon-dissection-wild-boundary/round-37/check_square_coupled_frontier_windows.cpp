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
           I mul=-1, ht=3*R/2;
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


int part,parts,flag[3]; long long arrived,assigned;
int LT[4]={0,1,2,2},RT[4]={1,2,2,0};
bool reduce(Box& B){
 Bounds F[3];for(int i=0;i<3;i++)F[i].init(B.p+3*i,i);
 for(int r=0;r<4;r++){
  for(int i=0;i<3;i++){
   auto *x=B.p+3*i;auto& f=F[i];
   for(auto& h:f.H0){I M=h.maxat(x,f.c);if(M<0)return false;h.cut(x,M*D);}
   for(int k=0;k<2;k++){int id=(fr[i]+(k?0:nz[i]-1))%4;if(i!=2&&id!=i)continue;auto &h=f.cap[k];I M=h.maxat(x,f.c);if(M<0)return false;h.cut(x,M*D);}
   int j=(i+1)%3;auto &g=F[j];auto *y=B.p+3*j;
   Lin &s=B.s[i]>0?f.r:f.l,&t=B.s[j]>0?g.l:g.r;
   I h=s.maxat(x,f.c),k=t.maxat(y,g.c),sl=min(diam,h)+min(diam,k)-L;
   if(sl<0)return false;s.cut(x,(sl+max(I(0),h-diam))*D);t.cut(y,(sl+max(I(0),k-diam))*D);
  }
  for(int k=0;k<4;k++){int i=LT[k],j=RT[k];if(i==j)continue;
   if((fr[i]+nz[i]-1)%4!=k||fr[j]!=(k+1)%4)continue;
   auto *x=B.p+3*i,*y=B.p+3*j;I u=x[1].hi,v=y[2].hi;bool a=flag[i]==1,b=flag[j]==2;
   if(a)u=max(u,F[i].l.maxat(x,F[i].c)*D/14142134+3);
   if(b)v=max(v,F[j].r.maxat(y,F[j].c)*D/14142134+3);
   if(u+v<D)return false;if(!a)x[1].lo=max(x[1].lo,D-v);if(!b)y[2].lo=max(y[2].lo,D-u);
  }
 }
 return true;
}
V vertex(int tag,int k){return tag?Z4[k]:E[k]*R;}
int sizeh(int tag){return tag?4:3;}
int left(int tag,int k){return tag?LT[k]:k;}
int right(int tag,int k){return tag?RT[k]:(k+1)%3;}
V map1(int tag,const Motion&m,V x){return tag?m.g(x):m.f(x);}
I margin(int tag,V x){return tag?hm(x):sm(x);}
V edgepoint(int tag,int k,I t){auto a=vertex(tag,k);return a+(vertex(tag,(k+1)%sizeh(tag))-a)*t;}
struct Sw{I l=0,h=D;};
bool tighten(Sw&t,I a,I b){if(a<0&&b<0)return false;if(a<0)t.l=max(t.l,-a*D/(b-a)-3);if(b<0)t.h=min(t.h,a*D/(a-b)+3);return t.l<=t.h;}
bool cutHost(int tag,Sw&t,V a,V b,I e){
 if(tag){for(V n:N)if(!tighten(t,H-n.dot(a)+e,H-n.dot(b)+e))return false;}
 else for(V n:E)if(!tighten(t,R/2+n.dot(a)+e,R/2+n.dot(b)+e))return false;
 return true;
}
bool can(int tag,V z,I dz,int i,const Motion m[],int depth){
 V w=map1(tag,m[i],z);I e=dz+m[i].e+pad;
 return margin(1-tag,w)>=-e&&(depth==0||!forced(1-tag,w,e,i,m,depth));
}

bool layout22; int commonTang,otherTang;
bool reduce22(Box& B){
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

struct Course {int n=0,id[3]{};Sw sw[4];};
Course courses[2][4];
const int NK=20; // B_j denotes the closed parameter bin [j/NK,(j+1)/NK], truncated at 1.
struct reachmap{unsigned char next[NK+1];};
void ident(reachmap &x){for(int j=0;j<=NK;j++)x.next[j]=j;}
int binof(I t){return max(0,min(NK,int(t*NK/D)));}
void allow(reachmap &x,Sw t){int a=binof(t.l),b=binof(t.h);for(int j=a;j<=b;j++)x.next[j]=max((int)x.next[j],b);}
void roll(reachmap&out,const reachmap* ch,const int *idx,int n,Sw t){
 int a=binof(t.l),b=binof(t.h);for(int k=a;k<=b;k++){int z=k;for(int l=0;l<n;l++)z=ch[idx[l]].next[z];out.next[k]=max(int(out.next[k]),min(b,z));}
}
void intersect(reachmap &a,Sw t){
 int l=binof(t.l),h=binof(t.h);for(int k=0;k<=NK;k++)a.next[k]=(k<l||k>h)?k:min(h,(int)a.next[k]);
}
bool full(const reachmap &a,Sw t){return a.next[binof(t.l)]>=binof(t.h);}
bool facetpart(int g,int k,int a,int b,V p,V q,Sw&t,I err) {
 V v=vertex(g,k),d=vertex(g,(k+1)%sizeh(g))-v;I den=d.dot(d),l=d.dot(p-v),r=d.dot(q-v),tol=err*22/10+300;
 return tighten(t,l-den*a/D+tol,r-den*a/D+tol)&&tighten(t,den*b/D-l+tol,den*b/D-r+tol);
}
long long calls=0;
void frontier(int tag,int i,V a,V b,Sw t,I old,I theta,int start,int steps,int md,const Motion m[],reachmap& ans){
 calls++;ident(ans);int g=1-tag;
 V p=map1(tag,m[i],a),q=map1(tag,m[i],b);I err=old+m[i].e+pad,ang=theta+m[i].delta+16;
 if(!cutHost(g,t,p,q,err))return;
 if(steps>=md||binof(t.l)==binof(t.h)){allow(ans,t);return;}
 int J[2],nc=0;for(int j=0;j<3;j++)if(j!=i)J[nc++]=j;reachmap ch[3];
 // Nonaligned continuation.  A single connected incoming subinterval with isolated
 // rim visits is covered by ONE closed interval per other owner, in either order.
 for(int h=0;h<2;h++){int j=J[h];frontier(g,j,p,q,t,err,ang,start,steps+1,md,m,ch[j]);if(full(ch[j],t)){allow(ans,t);return;}}
 int order[2]={J[0],J[1]};roll(ans,ch,order,2,t);swap(order[0],order[1]);roll(ans,ch,order,2,t);
 if(full(ans,t)|| (steps==1&&flag[i]==0))return;
 I nominalLength=start?14142137:21491402,tol=nominalLength*ang/D+160*steps;
 for(int h=0;h<sizeh(g);h++){
  V n=g?N[h]:E[h]*(-D);I bound=g?H:R/2;if(abs(n.dot(q-p))>tol)continue;
  Sw z=t;I f=n.dot(p)-bound,v=n.dot(q)-bound;
  if(!tighten(z,f+err,v+err)||!tighten(z,-f+err,-v+err))continue;
  auto& H0=courses[g][h];reachmap cc[3];int ind[3]={0,1,2};
  for(int t0=0;t0<H0.n;t0++){int j=H0.id[t0];Sw w=z;
   if(!facetpart(g,h,H0.sw[t0].l,H0.sw[t0+1].h,p,q,w,err)){ident(cc[t0]);continue;}
   if(j==i){ident(cc[t0]);allow(cc[t0],w);}
   else{cc[t0]=ch[j];intersect(cc[t0],w);}
  }
  roll(ans,cc,ind,H0.n,z);reverse(ind,ind+H0.n);roll(ans,cc,ind,H0.n,z);
  if(full(ans,t))return;
 }
}
I tofrac(int bin){return min(D,I(bin+1)*D/NK+2);}
bool tightenCourses(const Motion m[],I W,int md,int repeat){
 for(int step=0;step<repeat;step++)for(int tag=0;tag<2;tag++)for(int k=0;k<sizeh(tag);k++){
   auto& c=courses[tag][k];V a=vertex(tag,k),b=vertex(tag,(k+1)%sizeh(tag));
   for(int inv=0;inv<=1;inv++){
    int cur=0;
    for(int j=0;j<c.n;j++){
      int idx=inv?c.n-1-j:j,i=c.id[idx];reachmap r;frontier(tag,i,inv?b:a,inv?a:b,Sw{},0,0,tag,1,md,m,r);
      cur=r.next[cur];if(!inv)c.sw[idx+1].h=min(c.sw[idx+1].h,tofrac(cur));else c.sw[idx].l=max(c.sw[idx].l,D-tofrac(cur));
    }
    if(cur!=NK)return false;
   }
   for(int j=0;j<=c.n;j++){if(j>0)c.sw[j].l=max(c.sw[j].l,c.sw[j-1].l);if(c.sw[j].l>c.sw[j].h)return false;}
   for(int j=c.n-1;j>=0;j--)c.sw[j].h=min(c.sw[j].h,c.sw[j+1].h);
 }return true;
}

struct Aff {V n;I c;}; // non-scaled exact inequality n.x*x+n.y*y <= c*D 
using Rows=std::vector<Aff>;using HZ=__int128;
struct VD {double x,y;};
I cross(V a,V b){return a.x*b.y-a.y*b.x;}
I cross(V a,V b,V c){return cross(b-a,c-a);}
using PP=vector<VD>;
PP dclip(PP const&p,Aff c){
 PP out;if(p.empty())return out;
 VD u=p.back();double a=double(c.c)*D-c.n.x*u.x-c.n.y*u.y;
 for(auto v:p){double b=double(c.c)*D-c.n.x*v.x-c.n.y*v.y;
  if((a>0)!=(b>0)){double t=a/(a-b);out.push_back({u.x+(v.x-u.x)*t,u.y+(v.y-u.y)*t});}
  if(b>=0)out.push_back(v);u=v;a=b;
 }return out;
}
double darea(Rows const& h){
 PP p={{-1.5*D,-1.5*D},{1.5*D,-1.5*D},{1.5*D,1.5*D},{-1.5*D,1.5*D}};
 for(auto a:h){p=dclip(p,a);if(p.empty())return 0;}
 double ar=0;auto u=p.back();for(auto v:p){ar+=u.x*v.y-u.y*v.x;u=v;}return ar;
}
I iarea(Rows const&h){ // twice area of convex hull of coordinate-truncated exact vertices
 vector<V> p;int n=h.size();
 for(int i=0;i<n;i++)for(int j=0;j<i;j++){
  I det=cross(h[i].n,h[j].n);if(!det)continue;
  HZ a=(HZ(h[i].c)*h[j].n.y-HZ(h[j].c)*h[i].n.y)*D;
  HZ b=(HZ(h[i].n.x)*h[j].c-HZ(h[j].n.x)*h[i].c)*D;
  if(det<0){det=-det;a=-a;b=-b;}
  bool ok=true;for(auto w:h)if(HZ(w.n.x)*a+HZ(w.n.y)*b>HZ(w.c)*D*det){ok=false;break;}
  if(ok){V v={I(a/det),I(b/det)};assert(abs(v.x)<=2*D&&abs(v.y)<=2*D);p.push_back(v);}
 }
 sort(p.begin(),p.end(),[](V a,V b){return a.x!=b.x?a.x<b.x:a.y<b.y;});
 p.erase(unique(p.begin(),p.end(),[](V a,V b){return a.x==b.x&&a.y==b.y;}),p.end());
 if(p.size()<3)return 0;vector<V> h0;for(auto q:p){while(h0.size()>1&&cross(h0[h0.size()-2],h0.back(),q)<=0)h0.pop_back();h0.push_back(q);}
 size_t z=h0.size();for(int i=int(p.size())-2;i>=0;i--){auto q=p[i];while(h0.size()>z&&cross(h0[h0.size()-2],h0.back(),q)<=0)h0.pop_back();h0.push_back(q);}I s=0;for(size_t j=1;j<h0.size();j++)s+=cross(h0[j-1],h0[j]);return s;
}
Rows hostRows(int tag,I puff){
 Rows r;if(tag){for(auto n:N)r.push_back({n,H+puff});}
 else for(auto e:E)r.push_back({e*(-D),R/2+puff});return r;
}
Aff pullback(int origin,Aff y,const Motion&m){V a=map1(origin,m,{}),x=map1(origin,m,{D,0})-a,b=map1(origin,m,{0,D})-a;
 return {{y.n.dot(x),y.n.dot(b)},y.c-y.n.dot(a)+m.e*101/100+pad};}
struct ATest{int dest;V n;I c;};
vector<ATest> acap;
void initcaps(){
 vector<V> nn={{D,0},{0,D},{-D,0},{0,-D}};
 for(auto n:N)nn.push_back(n);for(auto n:E){nn.push_back(n);nn.push_back(n*(-D));}
 for(I c:{-D/4,D/4,0L,D/2,-D/2,D*3/4,-D*3/4})for(int g=0;g<2;g++)for(auto n:nn)acap.push_back({g,n,c});
}
long long areaChecks=0,areaHits=0;
bool areaReject(const Motion m[],int take){
 for(int k=0;k<take&&k<int(acap.size());k++){
  auto t=acap[k];int g=t.dest,s=1-g;Aff a={t.n,t.c};Rows dst=hostRows(g,-40);dst.push_back(a);
  double want=darea(dst);if(want<1000.*D)continue;
  Rows z=hostRows(g,40);z.push_back(a);Rows w=hostRows(s,40),rr[3],cases[8];for(int i=0;i<3;i++)for(auto b:z)rr[i].push_back(pullback(s,b,m[i]));
  double have=0;for(int mask=1;mask<=7;mask++){auto &r=cases[mask];r=w;for(int i=0;i<3;i++)if(mask>>i&1)r.insert(r.end(),rr[i].begin(),rr[i].end());
   have+=__builtin_popcount(mask)%2?darea(r):-darea(r);}
  if(have+880.*D>=want)continue;
  areaChecks++;I L0=iarea(dst),U0=0;
  for(int mask=1;mask<=7;mask++)U0+=(__builtin_popcount(mask)%2?1:-1)*iarea(cases[mask]);
  if(U0+800*D<L0){areaHits++;if(k)swap(acap[k],acap[k/3]);return true;}
 }return false;
}


struct Win{int g;V c;I r;};
vector<Win> wins;long long winScreens=0,winRejects=0;
void initwins(){ // fixed positive-area target squares in both coordinate systems
 for(int div:{5,9})for(int g=0;g<2;g++)for(int x=-div;x<=div;x+=2)for(int y=-div;y<=div;y+=2){
    V c={x*D/div,y*D/div};if(margin(g,c)<-D/12)continue;for(I r:{D/12,D/6,D/3})wins.push_back({g,c,r});
 }
}
I forcearea(int tag,const Motion m[],Win w,I ax,I bx,I ay,I by,int q,I want){
  I cx=(ax+bx)/2,cy=(ay+by)/2;V x={cx,cy};I rr=rad({(bx-ax+1)/2,(by-ay+1)/2})+8;
  if(margin(tag,x)<-rr-30)return 0;
  bool all=true,seen=false;
  for(int i=0;i<3;i++){V y=map1(tag,m[i],x);
    I rad0=rr+m[i].e+pad,dx=max(abs(y.x-w.c.x),abs(y.y-w.c.y));
    if(dx<=w.r-rad0){seen=true;continue;}
    if(margin(w.g,y)<-rad0)continue;
    if(dx>w.r+rad0&&margin(w.g,y)>rad0)return 0; // drop undecidable source mass, never certify it
    all=false;seen=true;
  }
  if(all&&margin(tag,x)>rr+40)return (bx-ax)*(by-ay);
  if(!q||!seen)return 0;
  I val=0;for(int i=0;i<=1;i++)for(int j=0;j<=1;j++){val+=forcearea(tag,m,w,i?cx:ax,i?bx:cx,j?cy:ay,j?by:cy,q-1,want-val);if(val>want)return val;}
  return val;
}
bool witnesswin(const Motion m[],Win w,int d){
  // Every certified cell is wholly in the true origin and every one of its three
  // choices is either outside the other host or inside the chosen target window.
  // Cells have disjoint interiors. Clip the *upper bound* of the receiving window
  // to an outward host if that saves area.
  Rows r=hostRows(w.g,40);
  r.push_back({{D,0},w.c.x+w.r});r.push_back({{-D,0},-w.c.x+w.r});r.push_back({{0,D},w.c.y+w.r});r.push_back({{0,-D},-w.c.y+w.r});
  I target2=iarea(r)+100*D, cap=min(4*w.r*w.r,(target2+1)/2);
  return forcearea(1-w.g,m,w,-3*D/2,3*D/2,-3*D/2,3*D/2,d,cap)>cap;
}
bool windowFilter(const Motion m[],int take,int depth){
 for(int k=0;k<take&&k<int(wins.size());k++){winScreens++;if(witnesswin(m,wins[k],depth)){winRejects++;if(k)swap(wins[k],wins[k/3]);return true;}}return false;
}

void recourse(int g,int side,int n,int a,int b=-1,int c=-1){
 auto&s=courses[g][side];s.n=n;s.id[0]=a;s.id[1]=b;s.id[2]=c;
 for(int j=0;j<=n;j++)s.sw[j]=Sw{};s.sw[0]={0,0};s.sw[n]={D,D};
}
void loadcourses(){for(int k=0;k<3;k++)recourse(0,k,2,k,(k+1)%3);if(layout22){
 recourse(1,0,1,1);recourse(1,1,3,1,0,2);recourse(1,2,1,2);recourse(1,3,2,2,1);
 }else {for(int k=0;k<4;k++)if(LT[k]==RT[k])recourse(1,k,1,LT[k]);else recourse(1,k,2,LT[k],RT[k]);}
}
bool allcourse(const Motion m[],I W,int depth,Stats&st){
 for(int tag=0;tag<2;tag++)for(int k=0;k<sizeh(tag);k++){
  auto& s=courses[tag][k];V a=vertex(tag,k),b=vertex(tag,(k+1)%sizeh(tag));
  Sw allowed[3];int cnt=s.n;for(int j=0;j<cnt;j++){
    int i=s.id[j];Sw z;if(!cutHost(1-tag,z,map1(tag,m[i],a),map1(tag,m[i],b),m[i].e+2*pad))return false;
    if((j==0&&z.l>0)||(j==cnt-1&&z.h<D))return false;
    s.sw[j].l=max(s.sw[j].l,z.l);s.sw[j+1].h=min(s.sw[j+1].h,z.h);allowed[j]=z;
  }
  auto possible=[&](I t,int i){return can(tag,edgepoint(tag,k,t),24,i,m,depth);};
  // Closed source prefixes and true target slot ownership. Enumerate every feasible
  // nondecreasing sampled assignment, respecting each root label at the endpoints.
  int an=W>D/6?4:W>D/12?8:W>D/24?14:22;unsigned code[23],fw[23],bw[23];
  for(int z=0;z<=an;z++){I t=D*z/an;code[z]=0;for(int j=0;j<cnt;j++)if((z||!j)&&(z<an||j==cnt-1)&&
    s.sw[j].l<=t&&s.sw[j+1].h>=t&&allowed[j].l<=t&&allowed[j].h>=t&&possible(t,s.id[j]))code[z]|=1u<<j;
    if(!code[z])return false;
  }
  unsigned cur=(1u<<cnt)-1;for(int z=0;z<=an;z++){fw[z]=cur&code[z];if(!fw[z])return false;cur=fw[z]|(fw[z]<<1)|(fw[z]<<2);}
  cur=(1u<<cnt)-1;for(int z=an;z>=0;z--){bw[z]=cur&code[z];if(!bw[z])return false;cur=bw[z]|(bw[z]>>1)|(bw[z]>>2);}
  for(int z=0;z<=an;z++){unsigned poss=fw[z]&bw[z];I t=D*z/an;for(int j=1;j<cnt;j++){
   if(!(poss&((1u<<j)-1)))s.sw[j].h=min(s.sw[j].h,t+2);
   if(!(poss>>j))s.sw[j].l=max(s.sw[j].l,t-2);
  }}
  for(int j=1;j<cnt;j++)if(s.sw[j].h<s.sw[j].l)return false;
 }return true;
}
bool esc2(int tag,int i,int j,const Motion m[],I W){
 for(int k=0;k<sizeh(tag);k++){
  auto&s=courses[tag][k];V u=vertex(tag,k),v=vertex(tag,(k+1)%sizeh(tag));
  V p=map1(tag,m[j],u),q=map1(tag,m[j],v);Sw t;
  if(!cutHost(1-tag,t,p,q,m[j].e+2*pad))continue;
  V P=map1(1-tag,m[i],p),Q=map1(1-tag,m[i],q);
  if(!cutHost(tag,t,P,Q,m[j].e+m[i].e+3*pad))continue;
  for(int hidx=0;hidx<s.n;hidx++){int h=s.id[hidx];if(h==j)continue;
   Sw T={max(t.l,s.sw[hidx].l), min(t.h,s.sw[hidx+1].h)};
   if(T.l>T.h||!cutHost(1-tag,T,map1(tag,m[h],u),map1(tag,m[h],v),m[h].e+2*pad))continue;
   int n=W>D/15?1:W>D/30?2:4;
   for(int c=0;c<n;c++){I lo=T.l+(T.h-T.l)*c/n,hi=T.l+(T.h-T.l)*(c+1)/n;V z=edgepoint(tag,k,(lo+hi)/2);I dz=(hi-lo)*(tag?71:108)/100+32;
    V x=map1(tag,m[j],z);if(can(tag,z,dz,h,m,1)&&can(1-tag,x,dz+m[j].e+pad,i,m,1))return true;
   }
  }
 }
 return false;
}
struct Mark{V z;I e;};

struct Anchor{V p;I e;int label;};
long long cutrad=0,cutreal=0;
bool anticross(int tag,int i,int j,const Motion m[],const vector<Mark> list[3]){
 vector<Anchor>a;
 for(int l:{i,j}){int h=i+j-l;for(auto t:list[l])if(margin(1-tag,map1(tag,m[h],t.z))<-(t.e+m[h].e+2*pad)){
   bool skip=false;for(auto x:a)if(x.label==l&&x.p.x==t.z.x&&x.p.y==t.z.y){skip=true;break;}
   if(!skip)a.push_back({t.z,t.e,l});}}
 int ct=0;for(auto x:a)if(x.label==i)ct++;if(ct<2||int(a.size())-ct<2)return false;
 // dclip only proposes an interior center. Recheck positive clearance exactly.
 V o={0,0};auto good=[&](V z){return margin(tag,z)>pad&&margin(1-tag,map1(tag,m[i],z))>m[i].e+2*pad&&margin(1-tag,map1(tag,m[j],z))>m[j].e+2*pad;};
 if(!good(o)){
  PP p={{-1.5*D,-1.5*D},{1.5*D,-1.5*D},{1.5*D,1.5*D},{-1.5*D,1.5*D}};
  for(auto w:hostRows(tag,-2*pad))p=dclip(p,w);
  for(int h:{i,j})for(auto w:hostRows(1-tag,-2*pad)){auto r=pullback(tag,w,m[h]);r.c-=205*m[h].e/100+4*pad;p=dclip(p,r);}
  if(p.size()<3)return false;double x=0,y=0;for(auto v:p){x+=v.x;y+=v.y;}o={I(x/p.size()),I(y/p.size())};if(!good(o))return false;
 }
 for(auto&x:a)x.p=x.p-o;
 for(V ray:{V{D,0},V{0,D},V{H,H},V{H,-H}}){
  struct W{Anchor z;bool hi;int len;};vector<W> v;
  for(auto z:a){I side=cross(ray,z.p)/D;if(abs(side)<=z.e+64)continue;v.push_back({z,side>0,1});}
  sort(v.begin(),v.end(),[](W x,W y){if(x.hi!=y.hi)return x.hi>y.hi;I z=cross(x.z.p,y.z.p);return z?z>0:x.z.p.norm()<y.z.p.norm();});
  for(int l=0;l<int(v.size());l++)for(int h=0;h<l;h++){
   auto&x=v[h];auto&y=v[l];if(x.z.label==y.z.label)continue;
   I e=x.z.e*rad(y.z.p)+y.z.e*rad(x.z.p)+x.z.e*y.z.e+100*D;
   if(x.hi!=y.hi||cross(x.z.p,y.z.p)>e){y.len=max(y.len,x.len+1);if(y.len>=4)return true;}
  }
 }return false;
}

long long rejcourse=0, rejtube=0;int tube_mode=1,area_mode=1,ofs=0,splitdep=7;
bool validnew(Box&b,Stats&st,int dep){
 bool red=layout22?reduce22(b):reduce(b);if(!red){st.h++;return false;}
 Motion m[3];I W=0;for(int i=0;i<3;i++){build(i,b,m[i]);W=max(W,m[i].e);}
 if(W>D/2)return true;loadcourses();
 int depth=W>D/18?1:W>D/35?2:W>D/60?3:4;
 if(!allcourse(m,W,depth,st)){st.two++;rejcourse++;return false;}
 if(W<D/4){
  size_t lim=W>D/9?35:W>D/16?100:W>D/25?300:W>D/50?1400:probes.size();
  for(size_t k=0;k<min(lim,probes.size());k++){auto z=probes[k];bool ok=false;
    for(int i=0;i<3;i++)if(can(z.tag,z.z,20,i,m,depth)){ok=true;break;}
    if(!ok){st.two++;if(k)swap(probes[k],probes[k/3]);return false;}}
 }
 // A no-hit floating pre-screen can only delay a rejection. Only exact Cramer
 // vertices and integer hull areas may certify a positive-area obstruction.
 if(area_mode&&W<D/6&&dep%8==ofs){if(areaReject(m,area_mode>1?acap.size():6)){st.two++;return false;}}
 if(area_mode>=3&&W<D/8&&dep%8==ofs&&windowFilter(m,4,7)){st.two++;return false;}
 if(tube_mode){
  int md=W>D/3?2:W>D/6?3:W>D/12?4:W>D/24?5:W>D/45?6:7;
  if(tube_mode>=2||dep%3==0){if(!tightenCourses(m,W,md,tube_mode>=3?2:1)){st.h++;rejtube++;return false;}}
 }
 if(W<D/6){
  vector<Mark> marks[2][3];
  for(int tag=0;tag<2;tag++)for(int k=0;k<sizeh(tag);k++){auto&s=courses[tag][k];for(int j=0;j<s.n;j++){int i=s.id[j];
    I a=s.sw[j].h,b=s.sw[j+1].l;if(a>b)continue;for(I t:{a,(3*a+b)/4,(a+b)/2,(a+3*b)/4,b}){V z=edgepoint(tag,k,t);marks[tag][i].push_back({z,40});marks[1-tag][i].push_back({map1(tag,m[i],z),m[i].e+pad});}
  }}
  for(int tag=0;tag<2;tag++)for(int i=0;i<3;i++)for(int j=0;j<i;j++)if(anticross(tag,i,j,m,marks[tag])){cutrad++;st.two++;return false;}
  for(int tag=0;tag<2;tag++)for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j){
   bool in=false,out=tag==0;for(auto mk:marks[tag][i]){V z=map1(tag,m[j],mk.z);I e=m[j].e+mk.e+2*pad;I d=margin(1-tag,z);if(d>e)in=true;if(d< -e)out=true;}
   if(in&&out&&!esc2(1-tag,i,j,m,W)){st.two++;return false;}
  }
 }
 return true;
}
void dfs(Box b,Stats& s,int d){
   if(d==splitdep){if(arrived++%parts!=part)return;assigned++;}
   s.depth=max(s.depth,d);s.nodes++;
   if(!validnew(b,s,d))return;
   if(d>=88){s.live++;s.print();for(int l=0;l<9;l++)printf("%lld %lld ",(long long)b.p[l].lo,(long long)b.p[l].hi);puts("");exit(1);}
   I length=-1;int sdim=3;
   for(int k=0;k<9;k++){I w=b.p[k].w()*(k%3==0?2:1);if(w>length){length=w;sdim=k;}}
   if(length<=2){s.live++;return;}
   auto o=b.p[sdim];b.p[sdim].hi=o.mid();dfs(b,s,d+1);
   b.p[sdim]={o.mid(),o.hi};dfs(b,s,d+1);
}



int ctl(){
 // fixed decimal 1e-7 enclosures, with m.e=60 units, for the auditor's exact
 // rational pose after rotating and scaling both tags to circumradius-one square.
 Motion m[3]{};V y[]={{-7970000,-1750000},{2830000,6890000},{370000,9250000}};
 V u[]={{-8253615,-5646046},{1061877,-9943461},{9698445,-2437246}};
 for(int i=0;i<3;i++){m[i].e=60;m[i].u=u[i];m[i].y=y[i];m[i].s=i==1?1:-1;m[i].v=E[i]*R;}
 initcaps();bool c=areaReject(m,int(acap.size()));Win w={1,{700000,5300000},D/35};
 bool ok=witnesswin(m,w,10);I cap=4*w.r*w.r;I mass=forcearea(0,m,w,-3*D/2,3*D/2,-3*D/2,3*D/2,10,D*D);printf("integer forced mass %lld vs window %lld (scale D^2)\n",(long long)mass,(long long)cap);printf("convex-cap hit %d; forced-window area hit %d\n",c,ok);return ok?0:1;
}

int main(int argc,char**argv){
 if(argc==2&&string(argv[1])=="control")return ctl();
 if(argc<8||argc>12)return 2;
 layout22=atoi(argv[1])==22;if(!layout22&&atoi(argv[1])!=211)return 2;
 int signs=atoi(argv[2]),code[3]={atoi(argv[3]),atoi(argv[4]),10},flags=atoi(argv[5]);part=atoi(argv[6]);parts=atoi(argv[7]);
 if(argc>=9)tube_mode=atoi(argv[8]);if(argc>=10)area_mode=atoi(argv[9]);if(argc>=11)splitdep=atoi(argv[10]);if(argc>=12)ofs=atoi(argv[11]);
 if(signs<0||signs>=8||flags<0||flags>=27||part<0||part>=parts||splitdep<0||splitdep>25||parts>(1<<splitdep))return 2;
 int fl=flags;Box b={};init();initcaps();initwins();for(int i=0;i<3;i++){
  int k=code[i]%4,n=code[i]/4;if(k<0||n<0||n>2)return 2;fr[i]=k;nz[i]=n;E5[i]=n==1?Z4[k]:N[k];flag[i]=fl%3;fl/=3;
  if(n==0){X[i]={H,-H};Y[i]={0,2*H};vm[i]=10000001;}
  if(n==2){X[i]={H,H};Y[i]={-2*H,0};vm[i]=4641018;}if(n==1){X[i]={D,0};Y[i]={-D,D};vm[i]=13290495;}
  b.s[i]=signs>>i&1?-1:1;b.p[3*i]={-vm[i],vm[i]};b.p[3*i+1]=b.p[3*i+2]={0,D};
  if(flag[i]==1){b.p[3*i]={-vm[i],-vm[i]+4};b.p[3*i+1]={0,0};}
  if(flag[i]==2){b.p[3*i]={vm[i]-4,vm[i]};b.p[3*i+2]={0,0};}
 }
 if(layout22){if(code[1]!=8||(nz[0]==0&&flag[0]))return 2;commonTang=flag[1];otherTang=flag[2];}
 else if((code[0]!=4&&code[0]!=8&&code[0]!=11)||(code[1]!=5&&code[1]!=8&&code[1]!=9))return 2;
 Stats st;dfs(b,st,0);printf("%d %d %d %d %d %d %d %d %lld %lld ",layout22?22:211,signs,code[0],code[1],flags,part,parts,splitdep,arrived,assigned);st.print();
 fprintf(stderr,"rad %lld win %lld/%lld ",cutrad,winRejects,winScreens);fprintf(stderr,"course %lld tube %lld calls %lld certifiedArea %lld of %lld\n",rejcourse,rejtube,calls,areaHits,areaChecks);return st.live?1:0;
}
