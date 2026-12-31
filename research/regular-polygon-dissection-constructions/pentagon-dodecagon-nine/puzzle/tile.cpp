#include <bits/stdc++.h>
using namespace std;
using P=complex<double>;
const double PI=acos(-1.),TAU=PI*2,eps=2e-8;
const int N=16;
double cross(P a,P b){return imag(conj(a)*b);}
double dot(P a,P b){return real(conj(a)*b);}
double turn(P x,P y){double t=arg(conj(x)*y);return t< -eps?t+TAU:t;}
struct M {
 P r,o;bool flip;
 P act(P x) const {return r*(flip?conj(x):x)+o;}
 P inv(P x) const {x=(x-o)*conj(r);return flip?conj(x):x;}
};
struct Poly {
 int n;
 P z[N],e[N];
 double angle[N];
 void init() {
    for(int j=0;j<n;j++){
        e[j]=z[(j+1)%n]-z[j];
        assert(abs(e[j])>eps);
        e[j]/=abs(e[j]);
    }
    for(int j=0;j<n;j++) {
        angle[j]=turn(e[j],-e[(j+n-1)%n]);
        assert(angle[j]>eps&&angle[j]<PI-eps);
    }
 }
 void read(){
    cin>>n;
    for(int j=0;j<n;j++){double x,y;cin>>x>>y;z[j]={x,y};}
    init();
 }
 Poly move(M m) const {
    Poly q;q.n=n;
    for(int i=0;i<n;i++)q.z[i]=m.act(z[m.flip?n-1-i:i]);
    q.init();return q;
 }
 bool sep(const Poly &q)const{
    for(int i=0;i<n;i++){
        int j=0;
        for(;j<q.n;j++)if(cross(e[i],q.z[j]-z[i])>eps)break;
        if(j==q.n)return true;
    }
    return false;
 }
 bool has(const Poly &q) const {
    for(int i=0;i<n;i++)for(int j=0;j<q.n;j++)
        if(cross(e[i],q.z[j]-z[i]) < -eps)return false;
    return true;
 }
 bool neighbor(const Poly &q)const {
    for(int i=0;i<n;i++)for(int j=0;j<q.n;j++)
        if(abs(e[i]+q.e[j])<eps && abs(cross(e[i],q.z[j]-z[i]))<eps
           && dot(e[i],q.z[j]-z[i])>eps && dot(e[i],q.z[(j+1)%q.n]-z[(i+1)%n])< -eps)return true;
    return false;
 }
};
struct Choice{int i,j;};
struct Gap{P p,r; double a;vector<Choice> options;};
using Join=array<long,7>;
set<Join> old;
int n,side;
Poly orig[N],placed[N],target;
int level[N];
M maps[N];
unordered_map<long long,bool> memo;
long long nodes,leaves,stuck,wins;
bool complete(int mask,double a) {
 if(a<eps)return a>=-eps;
 if(!mask)return false;
 long long key=llround(a*1e9)*(1<<N)+mask;
 auto it=memo.find(key);if(it!=memo.end())return it->second;
 int i=__builtin_ctz(mask),rest=mask^(1<<i);
 bool ok=complete(rest,a);
 for(int j=0;!ok&&j<orig[i].n;j++)ok=complete(rest,a-orig[i].angle[j]);
 memo[key]=ok;return ok;
}
bool gaps(int d,int mask,Gap &ans){
 bool first=true;
 for(int h=-1;h<d;h++){
    const Poly &src=h==-1?target:placed[level[h]];
    for(int j=0;j<src.n;j++){
        P p=src.z[j];
        struct Sector{P e,f;};
        Sector g[N+2];int size=0;
        bool skip=false;
        for(int k=-1;k<d;k++){
            auto &part=k==-1?target:placed[level[k]];
            int l=0;
            for(;l<part.n;l++)if(abs(part.z[l]-p)<eps) {
                if(k<h){skip=true;break;}
                P start=part.e[l],end=-part.e[(l+part.n-1)%part.n];
                if(k==-1)swap(start,end);
                g[size++]={start,end};break;
            }
            if(skip)break;
            if(l==part.n)for(l=0;l<part.n;l++){
                P a=p-part.z[l],b=p-part.z[(l+1)%part.n];
                if(abs(cross(part.e[l],a))<eps && dot(a,b)<0) {
                    P start=part.e[l];if(k==-1)start=-start;
                    g[size++]={start,-start};break;
                }
            }
        }
        if(skip)continue;
        for(int i=0;i<size;i++) {
            P r=g[i].f;
            double a=TAU;
            for(int t=0;t<size;t++)a=min(a,turn(r,g[t].e));
            if(a<eps||a>PI-eps)continue;
            if(!complete(mask,a))return false;
            Gap curr{p,r,a,{}};
            for(int k=0;k<n;k++)if(mask>>k&1) {
                for(int t=0;t<orig[k].n;t++)
                    if(complete(mask^(1<<k),a-orig[k].angle[t]))curr.options.push_back({k,t});
                if(!first&&curr.options.size()>=ans.options.size())break;
            }
            if(curr.options.empty())return false;
            if(first||curr.options.size()<ans.options.size()){ans=move(curr);first=false;}
        }
    }
 }
 if(first)stuck++;
 return !first;
}
void finish() {
 leaves++;
 int joined=0;
 for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(placed[i].neighbor(placed[j])){
     P o=maps[i].inv(maps[j].o),r=maps[i].inv(maps[j].act(1.))-o;
     auto id=[](P z){return lround(real(z)*1e6);};
     Join item{i,j,maps[i].flip!=maps[j].flip,id(o),id(o*P(0,-1)),id(r),id(r*P(0,-1))};
     if(!side)old.insert(item);
     else if(old.count(item))joined++;
 }
 if(side&&joined>=n-9){
    wins++;
    if(wins==1){cout<<"hit "<<joined<<endl;for(int i=0;i<n;i++)cout<<i<<" "<<maps[i].r<<" "<<maps[i].o<<" "<<maps[i].flip<<endl;}
 }
}
void dfs(int mask,int d){
 nodes++;
 if(!mask){finish();return;}
 Gap g;
 if(!gaps(d,mask,g))return;
 for(auto [i,j]:g.options)for(int fl:{0,1}){
     auto &q=orig[i];
     P r=g.r/(fl?conj(-q.e[(j+q.n-1)%q.n]):q.e[j]);
     M m{r,g.p-r*(fl?conj(q.z[j]):q.z[j]),bool(fl)};
     Poly b=q.move(m);
     if(!target.has(b))continue;
     int z=0;
     for(;z<d;z++){
         auto &a=placed[level[z]];
         if(!a.sep(b)&&!b.sep(a))break;
     }
     if(z<d)continue;
     placed[i]=b;level[d]=i;maps[i]=m;
     dfs(mask^(1<<i),d+1);
 }
}
int main() {
 int row,k;Poly a,b;
 while(cin>>row>>k>>n){
    a.read();b.read();
    for(int i=0;i<n;i++)orig[i].read();
    old.clear();memo.clear();wins=0;
    for(side=0;side<=1;side++){
       target=side?b:a;
       nodes=leaves=stuck=0;
       dfs((1<<n)-1,0);
       cerr<<row<<" "<<k<<" side "<<side<<" nodes "<<nodes<<" tilings "<<leaves<<" stuck "<<stuck<<" wins "<<wins<<" cache "<<memo.size()<<endl;
    }
 }
}
