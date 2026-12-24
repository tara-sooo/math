// A geometric clip at z1 contains the apex of the material owning its antipode z3.
// Includes tangencies and all determinant choices. Physical placement, not a fractional-only test.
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
I clipdepth;int thebar;V framePos[3];int cc,rootlab[4],clipped[3]={-1,0,1}; V E5[3]; int nz[3], fr[3], TF[3]={-1,-1,-1}; I vm[3]; V X[3],Y[3];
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
        V e=framePos[i];
        for(int n=0;n<4;n++){
            V m=N[n]*e.rev(-1);
            H0[n]={H-m.dot(w.Y0)+err, -m.dot(Yt),-m.dot(Yp),-m.dot(Yq)};
        }
        V M=Z4[i==2?1:0]*e.rev(-1);west={-8555000-M.dot(w.Y0)+err,-M.dot(Yt),-M.dot(Yp),-M.dot(Yq)};
        I er=(3*dt+3*dp)*dt/D+4500;
#ifdef CLIP0
        for(int k=0;k<2;k++){
           V qp=k?X[i].rev(-1):X[i], qp0=U.rev(-1)*qp;
           int corner=(fr[i]+(k?0:1))%4; I mul=(i>0&&corner==clipped[i])?1:-1, ht=3*R/2;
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
V csrc(int i,int j){V z=E[j]-E[i];return {z.x*D/(2*A),z.y*D/(2*A)};}

void buildclip(int i,Box &B,Motion&m){
 Range*x=B.p+3*i;I v=x[0].mid();V w=E5[i]*tilt(v),e=framePos[i];
 m.v=E[i]*R;m.y=e*V{(i!=1?-D:0)+x[1].mid(),x[2].mid()};m.s=B.s[i];m.u=w*E[i].rev(-m.s)*(-D);m.delta=x[0].w()*116/100+8;
 m.e=rad({x[1].w(),x[2].w()})+216*m.delta/100+640;
}

vector<V> grab[2];
void initBays(){
 for(int n:{5,11,23}){
   for(int a=0;a<=n;a++)for(int b=0;b+a<=n;b++){
    V p=(E[0]*R)*(D*a/n)+(E[1]*R)*(D*b/n)+(E[2]*R)*(D*(n-a-b)/n);
    p=p*(D-60); // move a rounded true-side sample strictly inside S
    if(sm(p)>8)grab[0].push_back(p);
   }
   for(int a=0;a<=n;a++)for(int b=0;b<=n;b++){
    V p={(a+b-n)*D/n,(a-b)*D/n};p=p*(D-60);
    if(hm(p)>8)grab[1].push_back(p);}
 }
}
struct ReqBay { V p;int tag; };

struct XP {int n=0; double x[14],y[14];};
struct XR {double a,b,c; };
static XP polyclip(const XP&p,const XR&v){
 XP q;if(!p.n)return q;double u=p.x[p.n-1],w=p.y[p.n-1],h=v.a*u+v.b*w+v.c;
 for(int l=0;l<p.n;l++){double x=p.x[l],y=p.y[l],s=v.a*x+v.b*y+v.c;
   if((s>0)!=(h>0)){double k=h/(h-s);q.x[q.n]=u+k*(x-u);q.y[q.n++]=w+k*(y-w);}
   if(s>0){q.x[q.n]=x;q.y[q.n++]=y;}h=s;u=x;w=y;}
 return q;
}
static I onefac(int tag,int k,V x){return tag?H-N[k].dot(x):R/2+E[k].dot(x);}
bool extraCover(const Motion m[],V arg[3][2][4],I val[3][2][4]){
 V basis[3]={{0,0},{D,0},{0,D}};
 for(int tag=0;tag<=1;tag++){
  int n=tag?4:3,nt=7-n;XP host;host.n=n;
  for(int k=0;k<n;k++){auto p=(tag?Z4[k]:E[k]*R)*(D-150);host.x[k]=double(p.x)/D;host.y[k]=double(p.y)/D;}
  XR neg[3][4];for(int i=0;i<3;i++){V ss[3];
    for(int l=0;l<3;l++)ss[l]=tag?m[i].g(basis[l]):m[i].f(basis[l]);
    for(int k=0;k<nt;k++){I p=-onefac(1-tag,k,ss[0]),a=-onefac(1-tag,k,ss[1]),b=-onefac(1-tag,k,ss[2]);
     neg[i][k]={double(a-p),double(b-p),double(p-m[i].e-2*pad)};}}
  for(int i=0;i<3;i++){int j=(i+1)%3,k=(i+2)%3;
   for(int s=0;s<nt;s++){XP p=polyclip(host,neg[j][s]);if(p.n<3)continue;
    for(int t=0;t<nt;t++){XP q=polyclip(p,neg[k][t]);if(q.n<3)continue;
     for(int h=0;h<q.n;h++){V pt={I(q.x[h]*D),I(q.y[h]*D)};if((tag?hm(pt):sm(pt))<=16)continue;
       V v=tag?m[j].g(pt):m[j].f(pt),w=tag?m[k].g(pt):m[k].f(pt);
       if((tag?sm(v):hm(v)) >= -m[j].e-pad||(tag?sm(w):hm(w)) >= -m[k].e-pad)continue;
       V z=tag?m[i].g(pt):m[i].f(pt);if((tag?sm(z):hm(z))< -m[i].e-pad)return false;
       for(int a=0;a<nt;a++){I e=-onefac(1-tag,a,z);if(e>val[i][tag][a]){val[i][tag][a]=e;arg[i][tag][a]=pt;}}
     }
    }
   }
  }
 }
 return true;
}
bool trimBays(Box&b){
 Motion m[3];for(int i=0;i<3;i++)buildclip(i,b,m[i]);
 V arg[3][2][4];I val[3][2][4];
 for(int i=0;i<3;i++)for(int g=0;g<2;g++)for(int n=0;n<4;n++)val[i][g][n]=-100*D;
 for(int tag=0;tag<2;tag++){
   int count=tag?3:4;int take=tag?64:46;
   for(int idx=0;idx<take;idx++){
    V p=grab[tag][idx]; V q[3];int w=-1;
    for(int i=0;i<3;i++){q[i]=tag?m[i].g(p):m[i].f(p);
      I marg=tag?sm(q[i]):hm(q[i]);
      if(marg>=-m[i].e-pad){if(w>=0){w=-2;break;}w=i;}
    }
    if(w==-1)return false;if(w<0)continue;
    for(int n=0;n<count;n++){
      I x=tag ? -R/2-E[n].dot(q[w]) : N[n].dot(q[w])-H;
      if(x>val[w][tag][n]){val[w][tag][n]=x;arg[w][tag][n]=p;}
    }
   }
 }
 if(!extraCover(m,arg,val))return false;
 for(int i=0;i<3;i++){auto*x=b.p+3*i;I o[3]={x[0].mid(),x[1].mid(),x[2].mid()};I dt=x[0].w(),dw=x[1].w()+x[2].w(),erro=(5*dt+3*dw)*dt/D+4500;
  V e=framePos[i];I om=4*A*D/(3*D+o[0]*o[0]/D);
  auto restrict=[&](Lin l){I k=l.maxat(x,o);if(k<0)return false;l.cut(x,k*D);return true;};
  for(int tag=0;tag<2;tag++)for(int n=0;n<(tag?3:4);n++){if(val[i][tag][n]<-10*D)continue;V p=arg[i][tag][n];
     if(tag){V nn=m[i].u*E[n].rev(m[i].s);V r=p-m[i].y;
        Lin a={R/2+E[n].dot(m[i].v)+nn.dot(r)+erro, turn(nn).dot(r)*om/D,-nn.dot(e),-nn.dot(turn(e))};if(!restrict(a))return false;
     }else{V q=m[i].f(p),d=q-m[i].y;
        Lin a={H-N[n].dot(q)+erro,-N[n].dot(turn(d))*om/D,-N[n].dot(e),-N[n].dot(turn(e))};if(!restrict(a))return false;}
  }
 }
 return true;
}

bool reduce(Box&b){
 for(int rec=0;rec<7;rec++){auto b0=b;if(rec==0&&!trimBays(b))return false;Motion m[3];I cap[3][3]={};I c[3][3];
  auto cut=[&](Range*x,I*c,Lin const&l){I M=l.maxat(x,c);if(M<0)return false;l.cut(x,M*D);return true;};
  for(int i:{0,2}){auto*x=b.p+3*i;auto&p=x[1],&q=x[2];
    if(p.hi<max(q.lo,-q.hi))return false;p.lo=max(p.lo,max(q.lo,-q.hi));q.lo=max(q.lo,-p.hi);q.hi=min(q.hi,p.hi);}
  for(int i=0;i<3;i++){for(int j=0;j<3;j++)c[i][j]=b.p[3*i+j].mid();buildclip(i,b,m[i]);}
  {auto *a=b.p,*b2=b.p+6;V v=E5[0]*tilt(c[0][0]),g=m[2].y-m[0].y,e=framePos[0],f=framePos[2];
   I dt=a[0].w(),d0=a[1].w()+a[2].w(),d2=b2[1].w()+b2[2].w(),om=4*A*D/(3*D+c[0][0]*c[0][0]/D);
   I h=v.dot(g)-3*R/2+(5*dt+3*(d0+d2))*dt/D+4500, vv=turn(v).dot(g)*om/D;
   Lin l0={h,vv,-v.dot(e),-v.dot(turn(e))},l2={0,0,v.dot(f),v.dot(turn(f))};
   I m0=l0.maxat(a,c[0]),m2=l2.maxat(b2,c[2]);l0.f+=m2;l2.f+=m0;
   if(!cut(a,c[0],l0)||!cut(b2,c[2],l2))return false;
  }
  // Recenter every slot: the preceding coupled cuts may move both midpoints.
  for(int i=0;i<3;i++){for(int j=0;j<3;j++)c[i][j]=b.p[3*i+j].mid();buildclip(i,b,m[i]);}
  for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(j!=i){
    V d=m[i].u*csrc(i,j).rev(m[i].s);I r=diam;for(auto n:N){I v=n.dot(d),u=H-n.dot(m[i].y)+m[i].e+pad;if(v>40&&u*D<v*r)r=max(I(0),u*D/v+16);}cap[i][j]=r;
  }
  for(int i=0;i<3;i++)for(int j=0;j<i;j++)if(cap[i][j]+cap[j][i]+32<L)return false;
  for(int i=0;i<3;i++){
    auto*x=b.p+3*i;auto*o=c[i];V e=framePos[i],y=m[i].y,bb=E5[i]*tilt(o[0]);I dt=x[0].w(),dw=x[1].w()+x[2].w();
    I omega=4*A*D/(3*D+o[0]*o[0]/D),err=(5*dt+3*dw)*dt/D+4500;
    auto plane=[&](V n,V v,I h){V d=v-y;Lin l={h+n.dot(d)+err,turn(n).dot(d)*omega/D,-n.dot(e),-n.dot(turn(e))};return cut(x,o,l);};
    if(i==0){
     if(!plane(bb,Z4[1],-3*R/2)||!plane(bb*(-D),Z4[0],3*R/2))return false;
     for(int k:{0,1})if(!plane(bb*V{D/2,A},Z4[k],0)||!plane(bb*V{D/2,-A},Z4[k],0))return false;
    }else{
     for(int k=0;k<4;k++){
       // Only true assigned corners must fit both foreign bases; a second geometric hit is not assumed away here.
       if(rootlab[k]==i&&!plane(bb*(-D),Z4[k],3*R/2))return false;
       if(rootlab[k]==i&&(!plane(bb*V{D/2,A},Z4[k],0)||!plane(bb*V{D/2,-A},Z4[k],0)))return false;
     }
    }
    for(int j=0;j<3;j++)if(i!=j){I t=max(I(1800000),L-cap[j][i]-48);
      V d=m[i].u*csrc(i,j).rev(m[i].s);for(V n:N){
        Lin l={H-n.dot(y)-t*n.dot(d)/D+err,-(t*n.dot(turn(d))/D)*omega/D,-n.dot(e),-n.dot(turn(e))};if(!cut(x,o,l))return false;}}
  }
  bool same=true;for(int k=0;k<9;k++)if(b0.p[k].lo!=b.p[k].lo||b0.p[k].hi!=b.p[k].hi){same=false;break;}if(same)break;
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

bool protected_bays(const Motion m[]){
 I r[3];V faces[3][3];
 for(int i=0;i<3;i++){
   r[i]=3*R/2-100;
   for(int j=0;j<3;j++)if(i!=j){
     V z=m[j].f(m[i].v); I sep=max(-hm(z),max(abs(z.x),abs(z.y))-D)-m[j].e-2*pad;
     // For any inverse square point compare the inverse map at the legal target: even slot 0's inverse error is uniform on Q.
     if(j==0)sep=max(sep,I(3000000));
     r[i]=min(r[i],max(I(1800000),sep));
   }
   faces[i][0]=m[i].y;int ix=1;
   for(int j=0;j<3;j++)if(j!=i)faces[i][ix++]=m[i].f(m[i].v+srcdir(i,j)*r[i]);
   // Source sector is forced throughout, including closure, so it must fit in the actual square.
   V a=m[i].v-E[i]*r[i];if(hm(m[i].f(a))< -m[i].e-pad)return false;
   for(V z:faces[i])if(hm(z)<-m[i].e-pad)return false;
 }
 for(int i=0;i<3;i++)for(int j=i+1;j<3;j++){
  bool no=false;
  for(int k=0;k<2&&!no;k++){int a=k?j:i,b=k?i:j;I e=m[a].e+m[b].e+4*pad;V in[3];for(int g=0;g<3;g++)in[g]=m[a].g(faces[b][g]);
   for(int l=0;l<3;l++){I bst=-100*D;for(auto w:in){
      I x=l==a?A*r[a]/D+E[a].dot(w)-R:R/2+E[l].dot(w);bst=max(bst,x);}
      if(bst<=e){no=true;break;}
   }
  }
  if(!no)return false;
 }
 return true;
}
struct BarInt{I a,b;};
bool interbar(I&lo,I&hi,I p,I q){if(p<0&&q<0)return false;if(p<0)lo=max(lo,(-p)*D/(q-p)-8);if(q<0)hi=min(hi,p*D/(p-q)+8);return lo<=hi;}
void walkbar(const Motion*m,int tag,int last,V a,V b,I e,I da, I lo,I hi,int dep,int bottom,vector<BarInt>&acc){
 for(int i=0;i<3;i++)if(i!=last){V c=tag?m[i].g(a):m[i].f(a),d=tag?m[i].g(b):m[i].f(b);I ee=e+m[i].e+pad,ad=da+m[i].delta+64;
 I l=lo,h=hi; int nn=tag?3:4;I P[4],Q[4];bool ok=true;
 for(int n=0;n<nn;n++){P[n]=tag?R/2+E[n].dot(c):H-N[n].dot(c);Q[n]=tag?R/2+E[n].dot(d):H-N[n].dot(d);if(!interbar(l,h,P[n]+ee,Q[n]+ee)){ok=false;break;}}
 if(!ok)continue;
 if(dep<=bottom){acc.push_back({l,h});continue;}
 for(int n=0;n<nn;n++)if(abs(P[n]-Q[n])<2*ad+2*pad){I t=l,u=h;if(interbar(t,u,ee-P[n],ee-Q[n]))acc.push_back({t,u});}
 walkbar(m,1-tag,i,c,d,ee,ad,l,h,dep-1,bottom,acc);
 }
}
bool fullbar(const Motion*m,int depth,int i){
 int f=fr[i];V a=Z4[f],b=Z4[(f+1)%4],p=m[i].g(a),q=m[i].g(b);I e=m[i].e+pad;
 for(int n=0;n<3;n++)if(R/2+E[n].dot(p)<-e||R/2+E[n].dot(q)<-e)return false;
 vector<BarInt> u;u.reserve(256);walkbar(m,0,i,p,q,e,m[i].delta+64,0,D,depth,1,u);
 sort(u.begin(),u.end(),[](BarInt x,BarInt y){return x.a<y.a;});I t=0;for(auto x:u){if(x.a>t)return false;t=max(t,x.b);if(t>=D)return true;}return false;
}

struct BJet {V z{},t[9]{};I rem=0;};
struct JStack {const Motion *m;I dt[3],dp[3],dq[3],dtheta[3],rot[3];V er[3];};
static void setupJS(JStack&h,const Box&b,const Motion*m){
 h.m=m;for(int i=0;i<3;i++){auto x=b.p+3*i;h.dt[i]=x[0].w();h.dp[i]=x[1].w();h.dq[i]=x[2].w();I v=x[0].mid();I w=4*A*D/(3*D+v*v/D);h.dtheta[i]=w*h.dt[i]/D;h.rot[i]=h.dt[i]*116/100+8;h.er[i]=framePos[i];}
}
static BJet jetgo(const JStack&h,int t,int i,const BJet&p){
 const Motion&m=h.m[i];BJet q;
 auto lin=[&](V v){return t?(m.u.rev(-1)*v).rev(m.s):m.u*v.rev(m.s);};
 q.z=t?m.g(p.z):m.f(p.z);I l=0;for(int k=0;k<9;k++){q.t[k]=lin(p.t[k]);l+=rad(p.t[k]);}
 V g=q.z-(t?m.v:m.y), a=h.er[i]*h.dp[i], b=turn(h.er[i])*h.dq[i];
 I d=h.dtheta[i];q.t[3*i]=q.t[3*i]+turn(g)*(t?-m.s*d:d);
 if(t){a=lin(a)*(-D);b=lin(b)*(-D);l+=h.dp[i]+h.dq[i]+32;}
 q.t[3*i+1]=q.t[3*i+1]+a;q.t[3*i+2]=q.t[3*i+2]+b;
 q.rem=p.rem+h.rot[i]*l/D+(2*h.dt[i]*h.dt[i]/D+16)*rad(g)/D+4096;
 return q;
}
static I jer(const BJet&p,V n){I e=p.rem+pad;for(int i=0;i<9;i++)e+=abs(n.dot(p.t[i]))+3;return e;}
static bool jout(int t,const BJet&p){
 int n=t?4:3;for(int k=0;k<n;k++){V z=t?N[k]:E[k];I v=t?H-z.dot(p.z):R/2+z.dot(p.z);if(v < -jer(p,z))return true;}return false;
}
static bool jin(int t,const BJet&p){
 int n=t?4:3;for(int k=0;k<n;k++){V z=t?N[k]:E[k];I v=t?H-z.dot(p.z):R/2+z.dot(p.z);if(v<=jer(p,z))return false;}return true;
}
static bool jforced(const JStack&h,int tag,const BJet&p,int skip,int d){
 for(int i=0;i<3;i++)if(i!=skip){auto q=jetgo(h,tag,i,p);if(!jin(1-tag,q))continue;
 bool all=true;for(int j=0;j<3;j++)if(j!=i){auto z=jetgo(h,1-tag,j,q);if(jout(tag,z))continue;
  if(d>1&&jforced(h,tag,z,j,d-1))continue;all=false;break;}
 if(all)return true;
 }return false;
}
static bool jbad(const JStack&h,int tag,V p,int d){
 BJet b;b.z=p;for(int i=0;i<3;i++){auto q=jetgo(h,tag,i,b);if(jout(1-tag,q))continue;
 if(!jforced(h,1-tag,q,i,d))return false;
 }return true;
}

static bool jtestroot(const JStack&h,int tag,const BJet&b,int d){
 if(!jin(tag,b))return false;
 for(int i=0;i<3;i++){auto q=jetgo(h,tag,i,b);if(jout(1-tag,q))continue;
 if(!jforced(h,1-tag,q,i,d))return false;}
 return true;
}
static bool jfollow(const JStack&h,int tag,V p,int d){
 BJet back[3];for(int i=0;i<3;i++){BJet o;o.z=tag?h.m[i].g(p):h.m[i].f(p);back[i]=jetgo(h,1-tag,i,o);}
 for(int mask:{3,5,6,1,2,4,7}){
   BJet b;b.z=p;int n=0;for(int i=0;i<3;i++)if(mask>>i&1){n++;for(int k=0;k<9;k++)b.t[k]=b.t[k]+back[i].t[k];}
   for(auto&w:b.t){w.x/=n;w.y/=n;}if(jtestroot(h,tag,b,d))return true;
 }
 return false;
}

static unsigned long long jetwins=0,followwins=0;
static bool jroot(const Motion*m,const Box&b,I W){
 if(W>D*2/5)return true;
 int d=W>D/15?1:W>D/28?2:3;JStack h;setupJS(h,b,m);Motion mm[3]={m[0],m[1],m[2]};for(auto&x:mm)x.e=0;
 int trial=0;for(size_t k=0;k<min(probes.size(),size_t(W>D/30?150:1100));k++){auto a=probes[k];if(!localbad(a.tag,a.z,mm,d))continue;
 if(jbad(h,a.tag,a.z,d)){if(k)swap(probes[k],probes[k/4]);jetwins++;return false;}
 if(trial<4&&jfollow(h,a.tag,a.z,d)){if(k)swap(probes[k],probes[k/4]);followwins++;return false;}
 if(++trial>=9||k>4800)break;
 }
 return true;
}


#include <cmath>
struct CP {
 int n=0;double x[36]{},y[36]{};
};
struct PathRow{double a=0,b=0,c=0;int tag=0,len=0,i=-1,j=-1,facet=0,sg=1;};
static CP cclip(const CP&p,const PathRow&r,double gap=0){
 CP q;if(!p.n)return q;double x=p.x[p.n-1],y=p.y[p.n-1],w=r.a*x+r.b*y+r.c-gap;
 auto add=[&](double a,double b){if(q.n<35){q.x[q.n]=a;q.y[q.n++]=b;}};
 for(int h=0;h<p.n;h++){double u=p.x[h],v=p.y[h],z=r.a*u+r.b*v+r.c-gap;
   if((z>0)!=(w>0)){double k=w/(w-z);add(x+k*(u-x),y+k*(v-y));}if(z>0)add(u,v);x=u;y=v;w=z;
 }if(q.n>=35)q.n=0;return q;
}
static CP pbase(int t){CP q;q.n=t?4:3;for(int i=0;i<q.n;i++){V z=t?Z4[i]:E[i]*R;q.x[i]=double(z.x)/D;q.y[i]=double(z.y)/D;}return q;}
static PathRow mkpr(const Motion*m,int t,int i,int j,int n,int sg){
 PathRow r;r.tag=t;r.i=i;r.j=j;r.len=(i>=0)+(j>=0);r.facet=n;r.sg=sg;V x[3]={{0,0},{D,0},{0,D}};I h[3];
 for(int k=0;k<3;k++){int s=t;V z=x[k];for(int b:{i,j})if(b>=0){z=s?m[b].g(z):m[b].f(z);s=1-s;}
  h[k]=sg*(s?H-N[n].dot(z):R/2+E[n].dot(z));}
 r.c=double(h[0])/D;r.a=double(h[1]-h[0])/D;r.b=double(h[2]-h[0])/D;return r;
}
static BJet jpath(const JStack&h,const PathRow&r,BJet b){int t=r.tag;for(int i:{r.i,r.j})if(i>=0){b=jetgo(h,t,i,b);t=1-t;}return b;}
struct pcells{int i;CP p;vector<PathRow> r;};
static bool witnessedPair(const JStack&h,int t,const BJet&b,int i,int j){
 if(!jin(t,b))return false;for(int n:{i,j}){auto a=jetgo(h,t,n,b);if(!jin(1-t,a))return false;
 for(int k=0;k<3;k++)if(k!=n&&!jout(t,jetgo(h,1-t,k,a)))return false;}return true;
}
static unsigned long long projwins=0;
static bool twoconflict(const JStack&h,int t){
 const Motion *m=h.m;auto host=pbase(t);int n=t?4:3,k=7-n;vector<PathRow> core;vector<pcells>v[3];
 for(int j=0;j<n;j++)core.push_back(mkpr(m,t,-1,-1,j,1));
 for(int i=0;i<3;i++){
  CP p=host;vector<PathRow> r;for(int j=0;j<k;j++){PathRow f=mkpr(m,t,i,-1,j,1);p=cclip(p,f);r.push_back(f);}
  int a=(i+1)%3,b=(i+2)%3;for(int j=0;j<n;j++){
   PathRow g=mkpr(m,t,i,a,j,-1);auto q=cclip(p,g);if(q.n<3)continue;
   for(int l=0;l<n;l++){auto w=mkpr(m,t,i,b,l,-1);CP z=cclip(q,w);if(z.n<3)continue;
    auto rs=r;rs.push_back(g);rs.push_back(w);v[i].push_back({i,z,rs});}
  }
 }
 for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)for(auto&a:v[i])for(auto&b:v[j]){
   auto p=a.p;for(auto&r:b.r){p=cclip(p,r);if(p.n<3)break;}if(p.n<3)continue;
   vector<PathRow> r=core;r.insert(r.end(),a.r.begin(),a.r.end());r.insert(r.end(),b.r.begin(),b.r.end());
   auto boxdist=[&](CP z){double lx=4,ly=4,hx=-4,hy=-4;for(int q=0;q<z.n;q++){lx=min(lx,z.x[q]);hx=max(hx,z.x[q]);ly=min(ly,z.y[q]);hy=max(hy,z.y[q]);}return min(hx-lx,hy-ly);};
   double lo=0,hi=boxdist(p)*.55;CP best=p;
   for(int it=0;it<8;it++){double w=(lo+hi)*.5;auto z=p;for(auto&c:r){z=cclip(z,c,w);if(z.n<3)break;}if(z.n>=3){lo=w;best=z;}else hi=w;}
   if(lo<=.0002)continue;
   double qx=0,qy=0;for(int l=0;l<best.n;l++){qx+=best.x[l];qy+=best.y[l];}qx/=best.n;qy/=best.n;
   BJet root;root.z={I(qx*D),I(qy*D)};if(witnessedPair(h,t,root,i,j)){return true;}
   sort(r.begin(),r.end(),[&](const PathRow&a,const PathRow&b){return a.a*qx+a.b*qy+a.c<b.a*qx+b.b*qy+b.c;});
   auto dj=[&](const PathRow&c){auto z=jpath(h,c,root);int u=c.tag^(c.len&1);V nn=(u?N[c.facet]*(-D):E[c.facet])*I(c.sg*D);
    vector<I> w(9);for(int k=0;k<9;k++)w[k]=nn.dot(z.t[k]);return w;};
   int l=std::min(int(r.size()),5);vector<vector<I>> all(l);for(int k=0;k<l;k++)all[k]=dj(r[k]);
   for(int a=0;a<l;a++)for(int bb=a+1;bb<l;bb++)for(int c=bb+1;c<l;c++){
    double A=r[a].a-r[c].a,B=r[a].b-r[c].b,C=r[bb].a-r[c].a,F=r[bb].b-r[c].b,det=A*F-B*C;if(fabs(det)<.08)continue;
    auto bq=root;I norm=0;for(int j=0;j<9;j++){double u=double(all[c][j]-all[a][j]),v=double(all[c][j]-all[bb][j]);
      bq.t[j]={I((u*F-v*B)/det),I((A*v-C*u)/det)};norm+=rad(bq.t[j]);}
    if(norm>D)for(auto&w:bq.t){w.x=w.x*D/norm;w.y=w.y*D/norm;}
    if(witnessedPair(h,t,bq,i,j)){return true;}
   }
 }
 return false;
}


bool valid(Box &b,Stats& st,int dep){
  if(!reduce(b)){st.h++;return false;}
  Motion m[3];I W=0;for(int i=0;i<3;i++){buildclip(i,b,m[i]);W=max(W,m[i].e);}
  if(!protected_bays(m)){st.two++;return false;}
  if(W<D/5&&!fullbar(m,W<D/32?5:W<D/15?4:3,thebar)){st.two++;return false;}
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

  struct Req {int tag,face; V a,b;bool pure;};
  Req rq[8];int nr=0;
  auto own=[&](int i,V p){V z=m[i].g(p);I e=m[i].e+pad;return sm(z)>=-e&&!forced(0,z,e,i,m,depth);};
  for(int n=0;n<4;n++){
    int l=rootlab[n],r=rootlab[(n+1)%4];V u=Z4[n],v=Z4[(n+1)%4]-u;
    I Lo=0,Hi=D;auto endm=[&](int i,bool pre){
       V a=m[i].g(u),b=m[i].g(u+v);for(auto e:E){I a0=R/2+e.dot(a)+m[i].e+2*pad,b0=R/2+e.dot(b)+m[i].e+2*pad;
         if(a0<0&&b0<0)return false;
         if(pre){if(a0<0)return false;if(b0<0)Hi=min(Hi,a0*D/(a0-b0)+4);}
         else{if(b0<0)return false;if(a0<0)Lo=max(Lo,-a0*D/(b0-a0)-4);}
       }return true;};
    if(!endm(l,true)||!endm(r,false)||Lo>Hi){st.two++;return false;}
    bool ended=false;int nn=W>D/6?4:W>D/13?8:W>D/25?12:16;
    for(int t=0;t<=nn;t++){
      I f0=D*t/nn;V p=u+v*f0;bool ll=own(l,p),rr=r==l?ll:own(r,p);
      if(l==r){if(!ll){st.two++;return false;}continue;}
      if(!rr)Lo=max(Lo,f0-2);if(!ll)Hi=min(Hi,f0+2);
      if(((!ll||ended)&&!rr)||(!ll&&t==0)||(!rr&&t==nn)||Lo>Hi){st.two++;return false;}if(!ll)ended=true;
    }
    if(l==r)rq[nr++]={l,n,u,u+v,false};
    else{if(Lo>0)rq[nr++]={l,n,u,u+v*Lo,false};if(Hi<D)rq[nr++]={r,n,u+v,u+v*Hi,false};}
  }
  for(int ii=0;ii<nr;ii++)for(int jj=0;jj<ii;jj++){
    auto a=rq[ii],b=rq[jj];if(a.tag==b.tag)continue;I e=m[a.tag].e+m[b.tag].e+4*pad;
    auto tr=[&](Req x,Req y,V p){return m[y.tag].f(m[x.tag].g(p));};
    V ab[2]={tr(a,b,a.a),tr(a,b,a.b)},ba[2]={tr(b,a,b.a),tr(b,a,b.b)};
    I va[2]={H-N[b.face].dot(ab[0]),H-N[b.face].dot(ab[1])},vb[2]={H-N[a.face].dot(ba[0]),H-N[a.face].dot(ba[1])};
    if(!((va[0]>e&&va[1]<-e)||(va[1]>e&&va[0]<-e))||!((vb[0]>e&&vb[1]<-e)||(vb[1]>e&&vb[0]<-e)))continue;
    if(a.pure||b.pure){st.two++;return false;}
    int ia=va[1]>e,ib=vb[1]>e;
    if(hm(ab[ia]) < -e || hm(ba[ib]) < -e){st.two++;return false;}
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
    if(localbad(a.tag,a.z,m,depth)){
       st.two++;if(k)swap(probes[k],probes[k/3]);return false;
    }
  }
  if(!jroot(m,b,W)){st.two++;return false;}if(dep%3==0&&W<D/5&&W>D/900){JStack js;setupJS(js,b,m);if(twoconflict(js,0)||twoconflict(js,1)){projwins++;st.one++;return false;}}return true;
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
 if(argc!=5)return 2;int signs=atoi(argv[1]);thebar=atoi(argv[2]);part=atoi(argv[3]);parts=atoi(argv[4]);
 if(signs<0||signs>7||thebar<1||thebar>2||part<0||part>=parts||parts>128)return 2;
 Box b{};for(int i=0;i<3;i++)b.s[i]=signs>>i&1?-1:1;init();initBays();
 rootlab[0]=0;rootlab[1]=1;rootlab[2]=thebar;rootlab[3]=2;
 for(int i=0;i<3;i++){
   if(i==0){fr[i]=0;E5[i]=framePos[i]=Z4[1];b.p[0]={-3400000,-2250000};b.p[1]={0,1000000};b.p[2]={-1000000,1000000};}
   else if(i==2){fr[i]=thebar==2?2:3;E5[i]=framePos[i]=Z4[3];b.p[6]={-5400000,5400000};b.p[7]={0,1000000};b.p[8]={-1000000,1000000};}
   else if(i==thebar){fr[i]=i==1?1:2;E5[i]=framePos[i]=N[fr[i]];b.p[3*i]={-4641018,4641018};b.p[3*i+1]={-H,-1000000};b.p[3*i+2]={-H,H};}
   else{fr[i]=i==1?1:3;E5[i]=Z4[fr[i]];framePos[i]=N[0];b.p[3*i]={-13290495,13290495};b.p[3*i+1]=b.p[3*i+2]={-H,H};}
 }
 Stats st;dfs(b,st,0);printf("%d %d %d %d %lld %lld ",signs,thebar,part,parts,arrived,assigned);st.print();return st.live?1:0;
}
