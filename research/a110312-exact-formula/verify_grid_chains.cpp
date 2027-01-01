// Exact fixed-phase grid-chain enumeration.  C++17, no external libraries.
// Optional argument --vectors prints the (doubled) endpoint numerators for
// all open nonempty chains, with first direction fixed east.
#ifdef NDEBUG
#error assertions must be enabled for this verifier
#endif
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_set>
#include <algorithm>
#include <vector>
using std::array; using Z=__int128_t; using I=std::int64_t; using U=std::uint64_t;
constexpr int MAXN=26;
constexpr I SCALE=1'000'000'000'000LL, RLO=1'414'213'562'373LL, HLO=455'089'860'562LL, TLO=643'594'252'905LL;
inline int sn(Z n){return (n>0)-(n<0);}
inline Z absz(Z n){return n<0?-n:n;}
// sign(a + b sqrt(2)).
inline int q2(Z a,Z b){
    int x=sn(a),y=sn(b);
    if(!x)return y; if(!y || x==y)return x;
    return x*sn(a*a-2*b*b);
}
// sign((a+b sqrt(2))+(c+d sqrt(2))h), where h>0, 2h^2=sqrt(2)-1.
inline int algebraic(Z a,Z b,Z c,Z d){
    int x=q2(a,b),y=q2(c,d);
    if(!x)return y;if(!y || x==y)return x;
    Z f=c*c+2*d*d,g=2*c*d;
    return x*q2(2*(a*a+2*b*b)+f-2*g,4*a*b-f+g);
}
struct F{int a=0,b=0,c=0,d=0; I v=0;
    F()=default;
    F(int A,int B,int C,int D):a(A),b(B),c(C),d(D),v(A*SCALE+B*RLO+C*HLO+D*TLO){}
};
inline F add(const F &x,const F &y){F v;v.a=x.a+y.a;v.b=x.b+y.b;v.c=x.c+y.c;v.d=x.d+y.d;v.v=x.v+y.v;return v;}
inline F sub(const F &x,const F &y){F v;v.a=x.a-y.a;v.b=x.b-y.b;v.c=x.c-y.c;v.d=x.d-y.d;v.v=x.v-y.v;return v;}
// Upper bound for error on projections of any pair in the one chain:
// at most MAXN increments, each component in x +/- y at most 4, so
// sum abs of irrational coefficients <= 12 MAXN < 1024.  Uses floors.
constexpr I E=1024;
inline int cmp(const F&x,const F&y){
    I f=x.v-y.v; if(f>E)return 1;if(f< -E)return -1;
    return algebraic(x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d);
}
struct Pt{array<F,4> z;};
inline Pt add(const Pt &a,const Pt &b){Pt p;for(int i=0;i<4;++i)p.z[i]=add(a.z[i],b.z[i]);return p;}
array<Pt,24> steps;array<Pt,MAXN+1> pos;array<int,MAXN> dirAt;array<U,MAXN+1> cnt{};
const int perpi[8]={1,3,0,2,1,3,0,2}, perps[8]={1,-1,-1,-1,-1,1,1,1};
inline int cross(int k,const Pt&a,const Pt&b){return perps[k]*cmp(b.z[perpi[k]],a.z[perpi[k]]);}
inline bool between(int k,const Pt&a,const Pt&b,const Pt&p){int d=(k%4==2); return cmp(p.z[d],a.z[d])*cmp(p.z[d],b.z[d])<=0;}
inline bool meet(const Pt&a,const Pt&b,int u,const Pt&c,const Pt&d,int v){
    const int i=cross(u,a,c),j=cross(u,a,d);if(i*j>0)return false;
    const int k=cross(v,c,a),l=cross(v,c,b);if(k*l>0)return false;
    return (i*j<0 && k*l<0) || (!i&&between(u,a,b,c))||(!j&&between(u,a,b,d))||
              (!k&&between(v,c,d,a))||(!l&&between(v,c,d,b));
}
inline void twoSquare(const F&x,Z*A){
    Z a=x.a,b=x.b,c=x.c,d=x.d,f=c*c+2*d*d,g=2*c*d;
    A[0]+=2*(a*a+2*b*b)-f+2*g; A[1]+=4*a*b+f-g;
    A[2]+=4*(a*c+2*b*d);A[3]+=4*(a*d+b*c);
}
inline bool tooFar(const Pt&a,const Pt&b){
    const Z x=a.z[0].v-b.z[0].v,y=a.z[1].v-b.z[1].v;
    const Z dif=x*x+y*y-4*Z(SCALE)*RLO;
    const Z er=2*E*(absz(x)+absz(y))+2*Z(E)*E+4*Z(SCALE);
    if(dif>er)return true;if(dif< -er)return false;
    Z A[4]={0,-8,0,0};twoSquare(sub(a.z[0],b.z[0]),A);twoSquare(sub(a.z[1],b.z[1]),A);
    return algebraic(A[0],A[1],A[2],A[3])>0;
}
bool want=false;std::unordered_set<U> vectors;
inline U encode(const Pt&p){
    U x=0;for(int i=0;i<2;++i){auto &a=p.z[i];for(int v:{a.a,a.b,a.c,a.d}){assert(-64<=v&&v<64);x=(x<<7)|U(64+v);}}
    return x;
}
void dfs(int n,int prev){cnt[n]++;if(want)vectors.insert(encode(pos[n]));if(n==MAXN)return;
    for(int k=0;k<24;k++){int dir=k/3;if((dir+4)%8==prev)continue;
        Pt b=add(pos[n],steps[k]);bool ok=true;for(int j=0;j<n;j++){if(tooFar(pos[j],b)){ok=false;break;}}
        if(!ok)continue;
        for(int j=0;j<n-1;j++){if(meet(pos[j],pos[j+1],dirAt[j],pos[n],b,dir)){ok=false;break;}}
        if(ok){pos[n+1]=b;dirAt[n]=dir;dfs(n+1,dir);}
    }
}
void init(){
    // Verify the floors from the algebraic sign routine, not floating point.
    assert(Z(RLO)*RLO<2*Z(SCALE)*SCALE && Z(RLO+1)*(RLO+1)>2*Z(SCALE)*SCALE);
    // These tighter enclosures of sqrt2 certify h and sqrt2*h by squaring.
    constexpr I Q=1'000'000'000'000'000'000LL,SR=1'414'213'562'373'095'048LL;
    assert(Z(SR)*SR<2*Z(Q)*Q && Z(SR+1)*(SR+1)>2*Z(Q)*Q);
    // SCALE^2/Q is integer exactly.
    const Z DQ=Z(SCALE)*SCALE/Q;
    assert(2*Z(HLO)*HLO < Z(SR-Q)*DQ && 2*Z(HLO+1)*(HLO+1)>Z(SR+1-Q)*DQ);
    assert(Z(TLO)*TLO < Z(SR-Q)*DQ && Z(TLO+1)*(TLO+1)>Z(SR+1-Q)*DQ);
    const int xx[8]={2,1,0,-1,-2,-1,0,1}, yy[8]={0,1,2,1,0,-1,-2,-1};
    for(int r=0;r<8;r++)for(int l=0;l<3;l++){
        auto co=[&](int q){int a=std::abs(q)==2?q:0,b=std::abs(q)==1?q:0;
            if(l==0)return F(0,0,a,b);if(l==1)return F(a,b,-a,-b);return F(a,b,0,0);};
        F X=co(xx[r]),Y=co(yy[r]);steps[r*3+l].z={X,Y,add(X,Y),sub(X,Y)};
    }
}
int main(int argc,char**argv){init();want=argc>1 && std::string(argv[1])=="--vectors";
    for(int k=0;k<3;k++){pos[1]=steps[k];dirAt[0]=0;dfs(1,0);}
    for(int i=1;i<=MAXN;i++)std::cout<<i<<" "<<cnt[i]<<"\n";
    constexpr array<U,27> expected={0,3,46,490,3724,22072,103386,379830,1077946,2372546,4024510,5332892,5593816,4513416,3097168,1795344,930680,438228,183992,69162,24208,8730,3288,988,372,64,0};
    if(cnt!=expected){std::cerr<<"unexpected depth counts\n";return 1;}
    if(want && vectors.size()!=357494){std::cerr<<"unexpected endpoint count\n";return 1;}
    if(want){std::vector<U> vv(vectors.begin(),vectors.end());std::sort(vv.begin(),vv.end());std::cout<<"displacements "<<vv.size()<<"\n"; for(auto v:vv){array<int,8>a;for(int i=7;i>=0;i--){a[i]=int(v&127)-64;v>>=7;}for(int x:a)std::cout<<" "<<x;std::cout<<"\n";}}
}
