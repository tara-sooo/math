// Triangle versus square, including boundary apices; normalized circumradius one.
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
bool reduce_box(Box &B){
    Bounds F[3];for(int i=0;i<3;i++)F[i].init(B.p+3*i,i);
    for(int rep=0;rep<4;rep++){
      for(int i=0;i<3;i++){
        Range *X=B.p+3*i;
        Bounds &f=F[i];
        for(auto&h:f.H0){
           I m=h.maxat(X,f.c);if(m<0)return false;
           h.cut(X,m*D);
        }
#ifdef CLIP0
        for(auto &h:f.cap){
            I m=h.maxat(X,f.c);if(m<0)return false;
            h.cut(X,m*D);
        }
#endif
        int j=(i+1)%3;
        Bounds &g=F[j];Range *Y=B.p+3*j;
        Lin &a=B.s[i]>0?f.r:f.l, &b=B.s[j]>0?g.l:g.r;
        I x=a.maxat(X,f.c),y=b.maxat(Y,g.c);
        I slack=min(diam,x)+min(diam,y)-L;
        if(slack<0)return false;
        a.cut(X,(slack+max(I(0),x-diam))*D);
        b.cut(Y,(slack+max(I(0),y-diam))*D);
      }
      // Count forward wings, allowing extra rim length in the closed-apex tangent cases.
      for(int fac=0;fac<4;fac++){
        bool filled=false;
        int zero=-1,Ln=0,Rn=0; Range *lp[3],*rp[3]; I l=0,r=0;
        bool ltan=false,rtan=false;
        for(int i=0;i<3;i++){
          if(nz[i]==0){if(fr[i]==fac)zero=i;continue;}
          if(nz[i]==2 && fr[i]==fac)filled=true;
          Range *q=B.p+3*i;
          if((fr[i]+nz[i]-1)%4==fac){
            lp[Ln++]=&q[1];l=max(l,q[1].hi);
#ifndef OPEN
            if((TF[i]==-1||TF[i]==1)&&q[0].lo<=4-vm[i]&&q[1].lo==0){
                ltan=true;l=max(l,F[i].l.maxat(q,F[i].c)*D/14142134+2);
            }
#endif
          }
          if(fr[i]==(fac+1)%4){
            rp[Rn++]=&q[2];r=max(r,q[2].hi);
#ifndef OPEN
            if((TF[i]==-1||TF[i]==2)&&q[0].hi>=vm[i]-4&&q[2].lo==0){
                rtan=true;r=max(r,F[i].r.maxat(q,F[i].c)*D/14142134+2);
            }
#endif
          }
        }
        if(filled)continue;
        bool direct=l+r>=D;
        if(zero<0){
          if(!direct)return false;
          if(Ln==1 && !ltan)lp[0]->lo=max(lp[0]->lo,D-r);
          if(Rn==1 && !rtan)rp[0]->lo=max(rp[0]->lo,D-l);
        }else{
          auto &zu=B.p[3*zero+1], &zl=B.p[3*zero+2];
          if(!direct && (l+zl.hi<D || r+zu.hi<D))return false;
          if(!direct){zl.lo=max(zl.lo,D-l);zu.lo=max(zu.lo,D-r);}
          if(Ln==1&&!ltan)lp[0]->lo=max(lp[0]->lo,D-max(r,zl.hi));
          if(Rn==1&&!rtan)rp[0]->lo=max(rp[0]->lo,D-max(l,zu.hi));
        }
      }
      for(int i=0;i<3;i++)if(nz[i]==0){
          Range &u=B.p[3*i+1],&l=B.p[3*i+2];
          if(u.hi+l.hi<D)return false;
          u.lo=max(u.lo,D-l.hi);l.lo=max(l.lo,D-u.hi);
      }
    }
    return true;
}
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

// Pick one outward support normal. Its actual inequality is tested below.
V worst(int tag,V x){
    if(tag==0){
        if(x.x<=-x.x/2-A*abs(x.y)/D)return {-D,0};
        return {D/2,x.y>=0?A:-A};
    }
    V h=N[0]; for(V n:N)if(n.dot(x)>h.dot(x))h=n;
    return h;
}
bool kill(int tag,V z,const Motion m[],Stats &st){
    int forced=0,opts=0;
    for(int i=0;i<3;i++){
        const auto& a=m[i];
        V x=tag?a.g(z):a.f(z);
        I gap=tag?sm(x):hm(x);
        if(gap < -a.e-pad)continue;
        if(gap < -pad){ V n=worst(1-tag,x);I y=tag?R/2:H; V h=tag?z:x; if(n.dot(x)>y+a.err(tag,h,n)+pad)continue;}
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
            I y=tag?H:R/2;
            I err=a.err(tag,h,l)+b.err(1-tag,tag?w:x,n)+b.delta*a.e/D;
            if(n.dot(w)<=y+err+pad){unique=false;break;}
        }
        if(!unique)continue;
        if(gap<=a.e+pad){
            for(int b=0;b<(tag?3:4);b++){
                V n=tag?E[b]*(-D):N[b];
                I q=tag?R/2:H;
                if(q-n.dot(x)<=a.err(tag,h,n)+pad){unique=false;break;}
            }
        }
        if(unique&&++forced==2){st.two++;return true;}
    }
    if(!opts){st.one++;return true;}
    return false;
}
#ifndef SIMPLE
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

#endif
// Necessarily owned source sections, one on each incident side.
bool arms(Box &B,const Motion m[],I W,int depth){
    V dir[3][3],end[3][3]; I len[3][3]; Bounds F[3];
    for(int i=0;i<3;i++)F[i].init(B.p+3*i,i);
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j){
        const auto &f=F[j]; bool forward=(j+1)%3==i;
        const auto &z=(forward==(m[j].s>0))?f.r:f.l;
        len[i][j]=max(I(0),L-min(diam,z.maxat(B.p+3*j,f.c))-32);
        V dif=E[j]-E[i];dir[i][j]={dif.x*D/(2*A),dif.y*D/(2*A)};
        end[i][j]=m[i].v+dir[i][j]*len[i][j];
    }
    for(int i=0;i<3;i++)for(int j=i+1;j<3;j++){
        I tol=m[i].e+m[j].e+2*pad;
        V x=m[j].g(m[i].y), y=m[i].g(m[j].y);
        for(int u=0;u<3;u++)if(u!=i){ V xe=m[j].g(m[i].f(end[i][u]));
          V nn=E[3-i-u];
          I y0=nn.dot(y)+R/2;
          if(abs(y0)<=tol)continue;
          for(int v=0;v<3;v++)if(v!=j){
             V mn=E[3-j-v]; I x0=mn.dot(x)+R/2;
             if(abs(x0)<=tol ||(x0<0&&y0<0))continue;
             I x1=mn.dot(xe)+R/2;
             if((x0>0?x1:-x1)>=-tol)continue;
             I y1=nn.dot(m[i].g(m[j].f(end[j][v])))+R/2;
             if((y0>0?y1:-y1)<-tol)return true;
          }
        }
    }
#ifndef SIMPLE
    if(W<D/8){
      for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j){
        for(int t=0;t<=4;t++){
           if(t==0 && j!=(i+1)%3)continue;
           V a=m[i].v+dir[i][j]*(len[i][j]*t/4), y=m[i].f(a);
           if(forced(1,y,m[i].e+pad,i,m,depth))return true;
        }
      }
    }
#endif
#ifndef SIMPLE
    if(W<D/7){
      int own[4]={},unique[4]={};
      for(int k=0;k<4;k++){
        for(int i=0;i<3;i++){
           bool counted=false;for(int j=0;j<nz[i];j++)if((fr[i]+j)%4==k)counted=true;
#ifdef CLIP0
           if(i==0)counted=false;
#endif
#ifndef ALLAPEXINTERIOR
           V dif=m[i].y-Z4[k];I err=m[i].e+pad;
           if(dif.dot(dif)<=err*err/D+pad)counted=true; // possible self-apex
#endif
           if(counted)own[k]|=1<<i;
        }
        unique[k]=own[k]==1?0:own[k]==2?1:own[k]==4?2:-1;
        if(unique[k]>=0){
           int i=unique[k]; V x=m[i].g(Z4[k]); I dx=m[i].e+pad;
           if(sm(x)<-dx || forced(0,x,dx,i,m,depth))return true;
        }
      }
      for(int k=0;k<4;k++){
        int k2=(k+1)%4,a=unique[k],b=unique[k2];
        if(a<0||b<0)continue; I la=0,lb=0;
        if(a==b){la=D;}
        else{
           int c=3-a-b; bool clean=false;
           for(int q=0;q<4;q++)if(unique[q]==c)clean=true;
           if(!clean)continue;
           I bwing=D,awing=D;
           if(nz[b]>0 && fr[b]==k2 && !(B.p[3*b].hi>=vm[b]-4&&B.p[3*b+2].lo==0))bwing=B.p[3*b+2].hi;
           if(nz[a]>0 && (fr[a]+nz[a]-1)%4==k && !(B.p[3*a].lo<=4-vm[a]&&B.p[3*a+1].lo==0))awing=B.p[3*a+1].hi;
           la=D-bwing;lb=D-awing;
        }
        V v=Z4[k2]-Z4[k]; 
        for(int side=0;side<2;side++){
          I l=side?lb:la;int i=side?b:a;
          if(l<2000)continue;
          for(int j=1;j<=4;j++){
             I t=l*j/4; V q=Z4[k]+v*(side?D-t:t),x=m[i].g(q);
             I dx=m[i].e+pad;
             if(sm(x)<-dx || forced(0,x,dx,i,m,depth))return true;
          }
        }
      }
    }
#endif
    return false;
}
long long visited,owned;
int part,parts;
bool valid(Box& B,Stats &st,int d){
    if((d<30||d%3==0)&&!reduce_box(B)){st.h++;return false;}
    if(d<7)return true;
    Motion m[3]; I W=0;
    for(int i=0;i<3;i++){build(i,B,m[i]);W=max(W,m[i].e);}
    if(W>D/3)return true;
#ifndef NOARMS
    if(arms(B,m,W,W>D/30?1:2)){st.two++;return false;}
#endif
    size_t cap=W>D/7?14:W>D/10?30:W>D/16?54:W>D/22?110:W>D/30?460:W>D/50?2200:probes.size();
    for(size_t p=0;p<min(probes.size(),cap);p++){
        if(kill(probes[p].tag,probes[p].z,m,st)){
            if(p)swap(probes[p],probes[p/4]);
            return false;
        }
    }
#ifndef SIMPLE
    if(W<D/20){
        int deep=W>D/30?1:W>D/44?2:W>D/60?3:5;
        for(size_t p=0;p<min(probes.size(),cap);p++){
            if(blocked(probes[p].tag,probes[p].z,m,deep)){st.two++;return false;}
        }
    }
#endif
    return true;
}
void search(Box B,Stats &st,int d,int stop){
    if(d==7){
        if(visited++%parts!=part)return;
        owned++;
    }
    st.depth=max(st.depth,d);st.nodes++;
    if(!valid(B,st,d))return;
    if(d>=stop){st.print();for(auto k:B.p)printf("%lld ",(long long)k.mid()); puts("");exit(1);}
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
    if(argc!=8 && argc!=9)return 2;
    if(argc==9){int t=stoi(argv[8]);if(t<0||t>=27)return 2;for(int i=0;i<3;i++){TF[i]=t%3;t/=3;}}
    init(); Box B={};
    int signs=stoi(argv[1]); part=stoi(argv[2]);parts=stoi(argv[3]); I clamp=stoll(argv[4]);
    if(signs<0||signs>=8||part<0||part>=parts||parts>1000000||clamp<0)return 2;
    Stats st;
    for(int i=0;i<3;i++){
       int code=stoi(argv[5+i]);int n=code/4,k=code%4;if(n<0||n>2)return 2;
       nz[i]=n;fr[i]=k; E5[i]=n==1?Z4[k]:N[k];
       if(n==2){X[i]={H,H};Y[i]={-2*H,0};vm[i]=4641018;}
       if(n==1){X[i]={D,0};Y[i]={-D,D};vm[i]=13290495;}
       if(n==0){X[i]={H,-H};Y[i]={0,2*H};vm[i]=10000001;}
       B.s[i]=signs>>i&1?-1:1;
       I w=min(vm[i],clamp);B.p[3*i]={-w,w};B.p[3*i+1]=B.p[3*i+2]={0,D};
       if(TF[i]>0){if(n==0||w!=vm[i])return 2; if(TF[i]==1){B.p[3*i]={-vm[i],-vm[i]+4}; B.p[3*i+1]={0,0};}else{B.p[3*i]={vm[i]-4,vm[i]};B.p[3*i+2]={0,0};}}
    }
#ifdef CLIP0
    if(nz[0]!=1||nz[1]!=2||nz[2]!=2||(fr[1]+2)%4!=fr[2])return 2;
#endif
    search(B,st,0,86);
    printf("%d %d %d %d %lld %d %d %d %lld %lld ",argc==9?stoi(argv[8]):-1,signs,part,parts,(long long)clamp,nz[0]*4+fr[0],nz[1]*4+fr[1],nz[2]*4+fr[2],visited,owned);st.print();
    return st.live==0?0:1;
}
