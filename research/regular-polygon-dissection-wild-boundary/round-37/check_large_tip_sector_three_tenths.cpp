// Two inverse square masks cross their opposite triangle bases. z0,z1 are clipped by 1,2.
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
int cc,rootlab[4],clipped[3]={-1,0,1}; V E5[3]; int nz[3], fr[3], TF[3]={-1,-1,-1}; I vm[3]; V X[3],Y[3];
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

// With every foreign closest-mask distance <=1/4, the low incidences form a
// 3-cycle. Normalize it to i -> (i+1)%3. z indexes the nearby diametrical end.
constexpr I lowrad=3000000;int zz[3];
struct Motion{V y,u,v;int s;I e;V f(V z)const{return y+u*(z-v).rev(s);}V g(V z)const{return v+(u.rev(-1)*(z-y)).rev(s);}};
V sd(int i,int j){V z=E[j]-E[i];return {z.x*D/(2*A),z.y*D/(2*A)};}
void build(int i,Box const& b,Motion&m){
 auto*x=b.p+3*i;I t=x[0].mid(), t2=t*t/D;V w={(D-t2)*D/(D+t2),2*t*D/(D+t2)};
 m.s=b.s[i];auto z=Z4[zz[i]]; m.v=E[i]*R;m.y=z*V{-D+x[1].mid(),x[2].mid()};m.u=z*w*sd(i,(i+1)%3).rev(-m.s);
 I dx=x[1].w(),dy=x[2].w();m.e=max(dx,dy)+42*min(dx,dy)/100+431*x[0].w()/100+640;
}
bool nearQ(V x,I t){I a=max(abs(x.x),abs(x.y)),b=min(abs(x.x),abs(x.y));if(a-b>=D)return (a-D)*(a-D)+b*b<=t*t;return (a+b-D)*H/D<=t;}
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
        I dx=dz+(tag?a.e:a.e)+pad;
        if((tag?sm(x):hm(x))<=dx)continue;
        bool all=true;
        for(int j=0;j<3;j++)if(i!=j){
            auto& b=m[j];
            V w=tag?b.f(x):b.g(x);
            I dw=dx+(tag?b.e:b.e)+pad;
            if((tag?hm(w):sm(w)) < -dw)continue;
            if(depth>1&&forced(tag,w,dw,j,m,depth-1))continue;
            all=false;break;
        }
        if(all)return true;
    }
    return false;
}

bool valid(Box&b,Stats&s,int dep){
 Motion m[3];I W=0,cap[3][3]={};
 for(int i=0;i<3;i++){auto*r=b.p+3*i;auto &v=r[0],&p=r[1],&q=r[2];
  auto cs=[&](I t){I t2=t*t/D;return V{(D-t2)*D/(D+t2),2*t*D/(D+t2)};};
  I wa=max(abs(v.lo),abs(v.hi));I cmin=cs(wa).x;
  I mm=2*D+lowrad-L*cmin/D+45;p.hi=min(p.hi,mm);
  V v0=cs(v.lo),v1=cs(v.hi);
  I pr=2*D+14142137*lowrad/D-L*(v0.x+v0.y)/D+50;
  I mr=2*D+14142137*lowrad/D-L*(v1.x-v1.y)/D+50;
  p.hi=min(p.hi,min(pr-q.lo,mr+q.hi));q.hi=min(q.hi,pr-p.lo);q.lo=max(q.lo,p.lo-mr);
  if(p.lo>p.hi||q.lo>q.hi){s.h++;return false;}
 }

 for(int i=0;i<3;i++){auto*p=b.p+3*i;auto &x=p[1],&y=p[2];if(x.hi<max(y.lo,-y.hi)){s.h++;return false;}x.lo=max(x.lo,max(y.lo,-y.hi));y.lo=max(y.lo,-x.hi);y.hi=min(y.hi,x.hi); build(i,b,m[i]);W=max(W,m[i].e);if(!nearQ(m[i].f(E[(i+1)%3]*R),lowrad+m[i].e+pad)){s.h++;return false;}}

 I r[3];V faces[3][3];
 for(int i=0;i<3;i++){r[i]=3*R/2-100;
   for(int j=0;j<3;j++)if(i!=j){V z=m[j].f(m[i].v);I sep=max(-hm(z),max(abs(z.x),abs(z.y))-D)-m[j].e-2*pad;r[i]=min(r[i],max(I(1428571),sep));}
   faces[i][0]=m[i].y;int ix=1;for(int j=0;j<3;j++)if(i!=j)faces[i][ix++]=m[i].f(m[i].v+sd(i,j)*r[i]);
   if(hm(m[i].f(m[i].v-E[i]*r[i]))< -m[i].e-pad){s.h++;return false;}for(V q:faces[i])if(hm(q)<-m[i].e-pad){s.h++;return false;}
 }
 for(int i=0;i<3;i++)for(int j=i+1;j<3;j++){bool no=false;for(int k=0;k<2&&!no;k++){
   int a=k?j:i,b=k?i:j;I e=m[a].e+m[b].e+4*pad;V in[3];for(int g=0;g<3;g++)in[g]=m[a].g(faces[b][g]);
   for(int l=0;l<3;l++){I bst=-100*D;for(auto w:in){I x=l==a?A*r[a]/D+E[a].dot(w)-R:R/2+E[l].dot(w);bst=max(bst,x);}if(bst<=e){no=true;break;}}}
   if(!no){s.two++;return false;}
 }

 for(int j=0;j<4;j++){auto z=Z4[j];bool ok=false;for(int i=0;i<3;i++)if((j+2)%4!=zz[i]&&sm(m[i].g(z))>=-m[i].e-pad)ok=true;if(!ok){s.h++;return false;}}
 for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j){
 V d=m[i].u*sd(i,j).rev(m[i].s);I r=2*D;
 for(V n:N){I v=n.dot(d),q=H-n.dot(m[i].y)+m[i].e+pad;if(v>20&&q*D<v*r) r=max(I(0),q*D/v+20);}cap[i][j]=r;}
 for(int i=0;i<3;i++)for(int j=0;j<i;j++)if(cap[i][j]+cap[j][i]+48<L){s.h++;return false;}
 V ends[3][3];for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j){I t=max(I(0),L-cap[j][i]-60);ends[i][j]=m[i].f(m[i].v+sd(i,j)*t);}
 for(int i=0;i<3;i++)for(int j=i+1;j<3;j++){I tol=m[i].e+m[j].e+4*pad;V x=m[j].g(m[i].y),y=m[i].g(m[j].y);
    for(int u=0;u<3;u++)if(u!=i){V n=E[3-i-u];I y0=n.dot(y)+R/2;if(abs(y0)<=tol)continue;V xe=m[j].g(ends[i][u]);
       for(int v=0;v<3;v++)if(v!=j){V nn=E[3-j-v];I x0=nn.dot(x)+R/2,x1=nn.dot(xe)+R/2;if(abs(x0)<=tol||(x0>0?x1:-x1)>=-tol)continue;
         I y1=n.dot(m[i].g(ends[j][v]))+R/2;if((y0>0?y1:-y1)<-tol){s.two++;return false;}}
    }
 }
 int depth=1;
 for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j){I t=max(I(0),L-cap[j][i]-60);
 for(int k=0;k<=4;k++){V q=m[i].v+sd(i,j)*(t*k/4),y=m[i].f(q);if(hm(y)<-m[i].e-pad||forced(1,y,m[i].e+pad,i,m,depth)){s.two++;return false;}}}
 size_t lim=W>D/8?60:W>D/20?300:W>D/50?1300:probes.size();
 for(size_t z=0;z<min(lim,probes.size());z++){auto p=probes[z];bool ok=false;for(int i=0;i<3;i++){
 V q=p.tag?m[i].g(p.z):m[i].f(p.z);I e=m[i].e+pad;if((p.tag?sm(q):hm(q)) >=-e&&!forced(1-p.tag,q,e,i,m,depth)){ok=true;break;}}
 if(!ok){s.two++;if(z)swap(probes[z],probes[z/3]);return false;}}
 return true;
}
void dfs(Box b,Stats&s,int d){s.nodes++;s.depth=max(s.depth,d);if(!valid(b,s,d))return;
 if(d>=64){s.live++;s.print();exit(1);}I mx=-1;int at=0;for(int k=0;k<9;k++){I w=b.p[k].w()*(k%3==0?4:1);if(w>mx){mx=w;at=k;}}if(mx<=2){s.live++;return;}auto o=b.p[at];b.p[at].hi=o.mid();dfs(b,s,d+1);b.p[at]={o.mid(),o.hi};dfs(b,s,d+1);}
int main(int ac,char**av){if(ac!=4)return 2;zz[0]=0;zz[1]=atoi(av[1]);zz[2]=atoi(av[2]);int s=atoi(av[3]);if(zz[1]<0||zz[1]>3||zz[2]<0||zz[2]>3||s<0||s>7)return 2;
 Box b{};for(int i=0;i<3;i++){b.s[i]=(s>>i&1)?-1:1;b.p[3*i]={-750000,750000};b.p[3*i+1]={0,1800000};b.p[3*i+2]={-1800000,1800000};}init();Stats st;dfs(b,st,0);printf("%d %d %d ",zz[1],zz[2],s);st.print();return st.live?1:0;}