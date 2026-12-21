// Uniform annulus test for triangle versus a near disk.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <cstdlib>
#include <string>
using namespace std;
using I=int64_t;
constexpr I D=10000000, A=8660254;
constexpr I pad=4000;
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

constexpr I angle=5235988;
I R,r,base,d,phi;
bool small,split_run,min_first;
int part,seen=0,taken=0;
I sm(V z){return R/2+min(z.x,-z.x/2-A*abs(z.y)/D);}
I len2(V z){return z.x*z.x+z.y*z.y;}
I sq(I n){return n*n;}
V phase(I t){
    I x=D,y=t,c=D,s=t,a=t*t/D;
    for(I i=2;i<=(small?20:16);i+=2){
        x=-x*a/(D*i*(i-1));
        y=-y*a/(D*i*(i+1));
        c+=x;s+=y;
    }
    return {c,s};
}
struct Range{
    I lo,hi;
    I mid()const{return (lo+hi)/2;}
    I w()const{return (hi-lo+1)/2;}
};
struct Parameters{
    Range x[3],q[3],b[3];
    int sign[3],mode[3];
};
I expansion(I v){
    if(v<=0)return 0;
    V t=phase(v);
    I c=t.x-100;
    I gap=D*D-r*r;
    I u=gap/d+2;
    for(int i=0;i<3;i++)u=gap/max(d,2*c-u)+2;
    return (u*(t.y+100)/r+1)*(small?1036:1012)/1000+2;
}
I reach(I q,I l,I h){
    V t=phase(q);
    I rho=t.x-t.y*D/(2*A)+100;
    return 2*rho*(phase(max(I(0),max(l,-h))).x+100)/D+2;
}
bool trim(Parameters &B){
    if(min_first){
        for(int i=1;i<3;i++){
            B.x[0].hi=min(B.x[0].hi,B.x[i].hi);
            B.x[i].lo=max(B.x[i].lo,B.x[0].lo);
            if(B.x[0].lo>B.x[0].hi)return false;
        }
    }
    I f[3],g[3],l[3],h[3];
    for(int i=0;i<3;i++){
        if(B.mode[i]){
            int s=B.mode[i];
            Range &x=B.x[i], &q=B.q[i];
            I lo=s>0?x.lo:-x.hi,hi=s>0?x.hi:-x.lo;
            lo=max(lo,2*angle-phi-6+q.lo);
            hi=min(hi,2*angle-phi+6+q.hi);
            if(lo>hi)return false;
            x=s>0?Range{lo,hi}:Range{-hi,-lo};
            q.hi=min(q.hi,hi-2*angle+phi+6);
            q.lo=max(q.lo,lo-2*angle+phi-6);
            if(q.lo>q.hi)return false;
        }
        auto t=B.x[i];
        I q=B.q[i].lo;
        f[i]=expansion(angle+2-t.lo-q);
        g[i]=expansion(angle+2+t.hi-q);
        if(B.mode[i]>0)g[i]=2*phi+4;
        if(B.mode[i]<0)f[i]=2*phi+4;
        l[i]=reach(q,angle-t.hi,angle-t.lo);
        h[i]=reach(q,angle+t.lo,angle+t.hi);
        if(min(l[i],h[i])<d)return false;
        if(B.sign[i]<0)swap(l[i],h[i]);
    }
    for(int k=0;k<4;k++)for(int i=0;i<3;i++){
        int j=(i+1)%3;
        if(h[i]+l[j]<2*D+d)return false;
        I gap=f[i]+g[j]-B.q[i].lo-B.q[j].lo;
        I slack=gap+B.b[i].hi-B.b[j].lo;
        if(slack<0)return false;
        B.b[i].lo=max(B.b[i].lo,B.b[j].lo-gap);
        B.b[j].hi=min(B.b[j].hi,B.b[i].hi+gap);
        for(int k0:{i,j})B.q[k0].hi=min(B.q[k0].hi,B.q[k0].lo+slack);
    }
    return true;
}
struct Motion{
    V c,u;
    int s;
    I e,m;
    V f(V z)const{return u*(z-c).rev(s);}
    V g(V z)const{return c+(u.rev(-1)*z).rev(s);}
    void init(Parameters &b,int i){
        V t=phase(b.x[i].mid()),Q=phase(b.q[i].mid()),p=phase(b.b[i].mid());
        I v=Q.y*D/(2*A);
        V B=t.rev(-1)*(2*v)-t*(Q.x-v);
        s=b.sign[i];
        c=E[i]*(B.rev(s)+V{R,0});
        u=E[i]*p*t*E[i].rev(-s)*(-D);
        e=base+116*b.x[i].w()/100+2*b.q[i].w()+2;
        m=e+b.x[i].w()+b.b[i].w();
    }
};
struct Probe{V z;int tag;};
vector<Probe> probes;
void init(){
    for(int n:{4,9,17,29,47}){
        for(int x=-n;x*2<=3*n;x++)for(int y=-n;y<=n;y++){
            V z={x*D/n,y*D/n};
            if(sm(z)>base/2+pad)probes.push_back({z,0});
            if(len2(z)<sq(r-pad))probes.push_back({z,1});
        }
    }
}
bool kill(Probe Z,Motion m[]){
    int forced=0,opts=0;
    for(int i=0;i<3;i++){
        auto &a=m[i];
        bool sole=true;
        if(!Z.tag){
            V x=a.f(Z.z);
            I len=len2(x);
            if(len>sq(D+a.e+pad))continue;
            opts++;
            if(len>=sq(r-a.e-pad))continue;
            for(int j=0;j<3;j++)if(j!=i){
                if(sm(m[j].g(x))>=-a.m-m[j].m-base/2-pad){sole=false;break;}
            }
        }else{
            V x=a.g(Z.z);
            I gap=sm(x);
            if(gap<-a.m-base/2-pad)continue;
            opts++;
            if(gap<=a.m+base/2+pad)continue;
            for(int j=0;j<3;j++)if(j!=i){
                if(len2(m[j].f(x))<=sq(D+a.m+m[j].e+pad)){sole=false;break;}
            }
        }
        if(sole&&++forced==2)return true;
    }
    return !opts;
}
I nodes,bad,pruned,live;
int depth,stop;
void solve(Parameters b,int level){
    // No probes or changed probe order before the deterministic partition.
    if(split_run&&level==17){
        if(seen++%4!=part)return;
        taken++;
    }
    depth=max(depth,level);nodes++;
    if(!trim(b)){pruned++;return;}
    I width=-1;
    Range *pick=nullptr;
    for(int i=0;i<3;i++){
        for(auto p:{b.x+i,b.q+i,b.b+i}){
            I score=p->w()*(p==b.b+i?1:2);
            if(score>width){width=score;pick=p;}
        }
    }
    if(level>=(split_run?17:12)){
        Motion m[3];I W=0;
        for(int i=0;i<3;i++){m[i].init(b,i);W=max(W,m[i].m);}
        size_t cap=W>D/6?0:W>D/11?25:W>D/17?55:W>D/26?159:W>D/35?530:W>D/50?1700:probes.size();
        for(size_t p=0;p<min(cap,probes.size());p++)if(kill(probes[p],m)){
            if(p)swap(probes[p],probes[p/4]);
            bad++;return;
        }
    }
    if(level>=stop||width<5){
        printf("unresolved %lld %d\n",(long long)nodes,level);
        for(int i=0;i<3;i++)printf("%lld %lld %lld\n",(long long)b.x[i].mid(),(long long)b.q[i].mid(),(long long)b.b[i].mid());
        exit(1);
    }
    Range old=*pick;
    pick->hi=old.mid();solve(b,level+1);
    *pick={old.mid(),old.hi};solve(b,level+1);
}
int main(int argc,char **argv){
    if(argc!=4&&argc!=5)return 2;
    int group=atoi(argv[1]),n=atoi(argv[2]),tangent=atoi(argv[3]);
    small=group<=8;
    switch(group){
        case 7:r=9009600;R=14513750;base=10;d=5130000;phi=4487990;break;
        case 8:r=9238700;R=14755759;base=10;d=5550000;phi=3926991;break;
        case 9:r=9396000;R=14922070;base=20;d=5840000;phi=3490659;break;
        case 10:r=9510000;R=15041232;base=20;d=6050000;phi=3141593;break;
        case 11:r=9590000;R=15195000;base=66000;d=6200000;phi=0;break;
        case 14:r=9749000;R=15365000;base=75000;d=6480000;phi=0;break;
        case 18:r=9848000;R=15475000;base=85000;d=6650000;phi=0;break;
        default:return 2;
    }
    if(tangent<0||tangent>1||n<0||n>(tangent?7:3)||(tangent&&group>10))return 2;
    split_run=group==7&&!tangent&&n>=2;
    if(split_run!=(argc==5))return 2;
    part=split_run?atoi(argv[4]):0;
    if(part<0||part>=4)return 2;
    min_first=split_run&&n==3;
    stop=74;init();
    for(int j=-tangent;j<=tangent;j++)for(int k=-tangent;k<=tangent;k++){
        Parameters b={};
        b.mode[0]=tangent;b.mode[1]=j;b.mode[2]=k;
        for(int i=0;i<3;i++){
            b.sign[i]=(tangent?(n>>i&1):(i<n))?-1:1;
            I w=small?8000000:7600000;
            I v=small?27100000:21100000;
            b.x[i]={-w,w};b.q[i]={0,w};
            b.b[i]={-v,v};
        }
        b.b[0]={0,0};
        solve(b,0);
    }
    if(split_run)printf("part %d %d %d ",part,seen,taken);
    printf("%d %d %d %lld %lld %lld %d\n",group,n,tangent,(long long)nodes,(long long)pruned,(long long)bad,depth);
}
