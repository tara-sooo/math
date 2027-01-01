
#include <bits/stdc++.h>
using namespace std;
struct E { int a,b,c,s,full; };
vector<E> e;
vector<int> wt,fl,cap;
int mate[16],bit[16],ne,W;
long long hist[5][4][3][2];
struct DS {
    int p[16],w[16],f[16];
    DS() {
        for(int i=0;i<ne;i++) p[i]=i,w[i]=wt[i],f[i]=fl[i];
    }
    int root(int a) const {while(p[a]!=a)a=p[a];return a;}
    bool join(int a,int b) {
        a=root(a);b=root(b);
        if(a==b)return true;
        if(w[a]+w[b]>4||f[a]+f[b]>1)return false;
        p[b]=a;w[a]+=w[b];f[a]+=f[b];return true;
    }
};
vector<vector<int>> patterns(int n,int w){
    vector<vector<int>> out;
    vector<int>a(n);
    function<void(int,int)> rec=[&](int i,int r){
        if(i==n){
            if(r)return;
            for(int k=0;k<n;k++)for(int s:{1,-1}){
                vector<int>b;
                for(int j=0;j<n;j++)b.push_back(a[(k+s*j+n)%n]);
                if(b<a)return;
            }
            out.push_back(a);return;
        }
        for(int j=0;j<=r;j++){a[i]=j;rec(i+1,r-j);}
    };
    rec(0,w);return out;
}
// sign(x+y*a), a^2=2+2sqrt(2)
int sg(long long x,long long y){
    if(!y)return (x>0)-(x<0);
    if(!x)return (y>0)-(y<0);
    if((x>0)==(y>0))return x>0?1:-1;
    long long X=x*x-2*y*y,Y=2*y*y;
    int z=X<0?-1:(X*X>2*Y*Y?1:-1);
    return x>0?z:-z;
}
long long det(vector<vector<long long>> a){
    int n=a.size();if(!n)return 1;
    long long z=0;
    for(int j=0;j<n;j++)if(a[0][j]){
        vector<vector<long long>> b(n-1,vector<long long>(n-1));
        for(int i=1;i<n;i++)for(int k=0,l=0;k<n;k++)
            if(k!=j)b[i-1][l++]=a[i][k];
        z+=(j%2?-1:1)*a[0][j]*det(b);
    }
    return z;
}
bool lengthOK(){
    map<pair<int,int>,int> rows;
    for(auto a:e)if(!a.full){
        auto key=make_pair(a.c,a.s);
        if(!rows.count(key))rows[key]=rows.size();
    }
    int r=rows.size();
    vector<long long>X(r),Y(r);
    for(auto [key,i]:rows)(key.first?Y:X)[i]=1;
    vector<vector<long long>> cols;
    for(int i=0;i<ne;i++)if(i<mate[i]){
        auto a=e[i],b=e[mate[i]];
        if(a.full&&b.full)continue;
        if(a.full||b.full){
            auto f=a.full?a:b,p=a.full?b:a;
            int j=rows.at({p.c,p.s});
            (f.c?Y:X)[j]--;continue;
        }
        vector<long long> col(r);
        col[rows.at({a.c,a.s})]++;
        col[rows.at({b.c,b.s})]++;
        cols.push_back(col);
    }
    int n=cols.size();unsigned positive=0;bool any=false;
    for(int m=0;m<(1<<n);m++){
        int k=__builtin_popcount((unsigned)m);if(k>r)continue;
        vector<int> cc;
        for(int j=0;j<n;j++)if(m>>j&1)cc.push_back(j);
        for(int rr=0;rr<(1<<r);rr++){
            if(__builtin_popcount((unsigned)rr)!=k)continue;
            vector<int> ri;
            for(int j=0;j<r;j++)if(rr>>j&1)ri.push_back(j);
            vector<vector<long long>> a(k,vector<long long>(k));
            for(int i=0;i<k;i++)for(int j=0;j<k;j++)
                a[i][j]=cols[cc[j]][ri[i]];
            long long D=det(a);if(!D)continue;
            vector<long long> xx(k),yy(k);bool ok=true;
            for(int j=0;j<k;j++){
                auto b=a;
                for(int i=0;i<k;i++)b[i][j]=X[ri[i]];
                xx[j]=det(b);
                for(int i=0;i<k;i++)b[i][j]=Y[ri[i]];
                yy[j]=det(b);
                if(sg(xx[j],yy[j])*(D>0?1:-1)<0){ok=false;break;}
            }
            if(!ok)continue;
            for(int i=0;i<r;i++){
                long long x=-D*X[i],y=-D*Y[i];
                for(int j=0;j<k;j++){
                    x+=cols[cc[j]][i]*xx[j];
                    y+=cols[cc[j]][i]*yy[j];
                }
                if(x||y){ok=false;break;}
            }
            if(!ok)continue;
            any=true;
            for(int j=0;j<k;j++)
                if(sg(xx[j],yy[j]))positive|=1u<<cc[j];
        }
    }
    return any&&positive==((1u<<n)-1);
}
bool rootsOK(const DS& d,const vector<int>& good){
    int grp[16],p[4][2]={},used[4][2]={};
    for(int i=0;i<ne;i++){
        auto z=find(good.begin(),good.end(),d.root(i));
        grp[i]=z==good.end()?3:z-good.begin();
    }
    for(int g=0;g<4;g++){
        int v=0;
        for(int i=0;i<ne;i++)if(grp[i]==g&&wt[i]==2)v++;
        p[g][0]=g==3?3:1;p[g][1]=2-v+(g==3?2:0);
    }
    for(unsigned m=0;m<(1u<<ne);m++){
        bool fine=true;memset(used,0,sizeof used);
        int added[4]={},J[2]={},split[2]={};
        for(int i=0;i<ne;i++){
            int g=grp[i],c=cap[i];
            if(m>>i&1){
                if(++used[g][c]>p[g][c]){fine=false;break;}
                J[c]++;if(wt[i])split[c]++;
            }else if(fl[i])added[g]++;
        }
        if(!fine)continue;
        if(J[0]<2||J[1]<2||8+split[0]>4*J[0]||
           4+split[1]>2*J[1])continue;
        for(int g=0;g<4;g++)
            if(added[g]>p[g][0]+p[g][1]-used[g][0]-used[g][1])
                fine=false;
        if(!fine)continue;
        for(int c=0;c<2;c++){
            vector<int> vs;
            for(int i=0;i<ne;i++)if(cap[i]==c)vs.push_back(i);
            int n=vs.size();
            for(int i=0;i<n;i++)if(m>>vs[i]&1){
                int j=(i+1)%n,count=wt[vs[i]]>0;
                while(!(m>>vs[j]&1)){
                    count+=wt[vs[j]]>0;j=(j+1)%n;
                }
                count+=wt[vs[j]]>0;
                if(count>(c?2:4)){fine=false;break;}
            }
        }
        if(fine)return true;
    }
    return false;
}
void leaf(const DS& d){
    vector<int> good,bad;
    for(int i=0;i<ne;i++)if(d.root(i)==i){
        if(d.w[i]==4&&d.f[i]==1)good.push_back(i);
        else bad.push_back(i);
    }
    if(good.size()!=3||(bad.size()!=2&&bad.size()!=3))return;
    int sumw=0,sumf=0;
    for(int j:bad)sumw+=d.w[j],sumf+=d.f[j];
    if(sumw!=4||sumf!=1)return;
    if(!lengthOK()||!rootsOK(d,good))return;
    int sq=0;
    vector<int> angles;
    vector<array<int,4>> inv;
    for(int b:bad){
        int a=0;array<int,4> u{};
        for(int i=0;i<ne;i++)if(d.root(i)==b){
            if(wt[i]==1){u[0]++;a+=3;}
            else if(wt[i]==2){u[1]++;a-=2;sq++;}
            else if(cap[i]==0){u[2]++;a+=4;}
            else{u[3]++;a-=4;}
        }
        angles.push_back((a%8+8)%8);inv.push_back(u);
    }
    bool safe=bad.size()==2?(angles[0]==0||angles[0]==4):
        all_of(angles.begin(),angles.end(),[](int a){return a%2==0;});
    assert(sq<=2);
    hist[W][bad.size()][sq][!safe]++;
    cout<<"LABEL "<<W<<" "<<bad.size()<<" | ";
    for(int i=0;i<ne;i++){cout<<e[i].s+8*e[i].c<<":"<<mate[i]<<":"<<bit[i]<<" ";}
    cout<<"| ";for(int a:angles)cout<<a<<" ";
    cout<<endl;
    if(!safe){
        assert(W==4&&bad.size()==2&&sq==1);
        sort(angles.begin(),angles.end());sort(inv.begin(),inv.end());
        assert((angles==vector<int>{3,5}));
        assert((inv==vector<array<int,4>>{{1,0,0,0},{1,1,0,1}}));
        int sp[4]={},cr[4]={},R=0,S=0;
        for(int i=0;i<ne;i++)if(e[i].c==1){
            sp[e[i].s]++;
            if(e[mate[i]].c==0)cr[e[i].s]++;
            else if(i<mate[i]){if(bit[i])R++;else S++;}
        }
        for(int i=0;i<4;i++)assert(sp[i]==2&&cr[i]==1);
        assert(R==2&&S==0);
    }
}
void dfs(unsigned mask,DS d){
    if(!mask){leaf(d);return;}
    int i=__builtin_ctz(mask);mask^=1u<<i;E a=e[i];
    for(unsigned m=mask;m;m&=m-1){
        int j=__builtin_ctz(m);E b=e[j];
        if(a.full&&b.full&&a.c!=b.c)continue;
        if(a.full&&!b.full&&a.c>=b.c)continue;
        if(b.full&&!a.full&&b.c>=a.c)continue;
        for(int z=0;z<2;z++){
            DS dd=d;
            if(!dd.join(a.a,z?b.b:b.a)||
               !dd.join(a.b,z?b.a:b.b))continue;
            mate[i]=j;mate[j]=i;bit[i]=bit[j]=z;
            dfs(mask^(1u<<j),dd);
        }
    }
}
int main(){
    for(W=0;W<=4;W++)
    for(auto o:patterns(8,4-W))for(auto s:patterns(4,W)){
        e.clear();wt.clear();fl.clear();cap.clear();
        for(int c=0;c<=1;c++){
            auto p=c?s:o;int n=p.size(),start=wt.size();
            for(int i=0;i<n;i++){
                int v=wt.size();
                wt.push_back(c?2:1);fl.push_back(0);cap.push_back(c);
                for(int j=0;j<p[i];j++){
                    wt.push_back(0);fl.push_back(1);cap.push_back(c);
                }
                for(int j=0;j<=p[i];j++)
                    e.push_back({v+j,j==p[i]&&i==n-1?start:v+j+1,
                                 c,i,p[i]==0});
            }
        }
        ne=e.size();assert(ne==16);
        dfs((1u<<ne)-1,DS());
    }
    for(int w=0;w<=4;w++)for(int b=2;b<=3;b++)
    for(int v=0;v<=2;v++)
        if(hist[w][b][v][0]||hist[w][b][v][1])
            cout<<w<<" "<<b<<" "<<v<<" "
                <<hist[w][b][v][0]<<" "<<hist[w][b][v][1]<<endl;
    assert(hist[3][3][1][0]==12);
    assert(hist[4][2][1][1]==384);
    assert(hist[4][3][1][0]==320);
    long long all=0;
    for(auto& a:hist)for(auto& b:a)for(auto& v:b)
        for(auto x:v)all+=x;
    assert(all==716);
}

