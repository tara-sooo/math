#pragma once
// Search with floating-point coordinates, accept only integer certificates.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <complex>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using P=complex<double>;
using L=int64_t;
using W=__int128_t;
constexpr L U=1000000000000000LL;
constexpr double EPS=1e-8;
struct V {
    L x,y;
    void read(){cin>>x>>y;assert(cin&&abs(x)<=5*U&&abs(y)<=5*U);}
    P approx()const{return P(x,y)/double(U);}
};
V center(P p){
    assert(abs(p)<4);
    return {llround(p.real()*U),llround(p.imag()*U)};
}
struct Motion {
    V o,r;int s;
    void read(){o.read();r.read();cin>>s;assert(abs(s)==1);}
    P apply(P x)const{return o.approx()+r.approx()*(s==1?x:conj(x));}
    // At a grid center, each scaled output coordinate has error at most 10.
    V image(V x)const{
        assert(abs(x.x)<=4*U&&abs(x.y)<=4*U);
        V v{o.x+L((W(r.x)*x.x-s*W(r.y)*x.y)/U),
            o.y+L((W(r.y)*x.x+s*W(r.x)*x.y)/U)};
        assert(abs(v.x)<=10*U&&abs(v.y)<=10*U);
        return v;
    }
};
struct Line {
    V n; L h;
    void read(){n.read();cin>>h;assert(abs(h)<=5*U);}
    // +1 and -1 assert a strict half-plane for the whole ball.
    int sign(V p,L radius)const{
        W q=W(n.x)*p.x+W(n.y)*p.y+W(h)*U;
        W margin=W(abs(n.x)+abs(n.y)+2)*radius+W(150)*U;
        return q>margin?1:q< -margin?-1:0;
    }
};
struct Poly {
    int n; P z[15],d[15]; Line edges[15];
    void read(){
        cin>>n;assert(n>=3&&n<15);
        for(int j=0;j<n;j++){
            V v;v.read();z[j]=v.approx();edges[j].read();
        }
        for(int j=0;j<n;j++){
            auto v=z[(j+1)%n]-z[j];d[j]=conj(v)/abs(v);
        }
    }
    int has(P t)const{
        bool ok=true;
        for(int j=0;j<n;j++){
            double h=imag((t-z[j])*d[j]);
            if(h< -EPS)return -1;
            if(h<=EPS)ok=false;
        }
        return ok;
    }
    bool contains(V p,L r)const{
        for(int j=0;j<n;j++)if(edges[j].sign(p,r)!=1)return false;
        return true;
    }
    bool avoids(V p,L r)const{
        for(int j=0;j<n;j++)if(edges[j].sign(p,r)==-1)return true;
        return false;
    }
    P sample(int i)const{
        if(!i){P t=0;for(int j=0;j<n;j++)t+=z[j];return t/double(n);}
        int j=(i-1)%n,k=(i-1)/n;
        if(k==0)return (z[j]*997.+z[(j+1)%n]*2.+z[(j+n-1)%n])/1000.;
        if(k==1)return (z[j]*501.+z[(j+1)%n]*498.+z[(j+n-1)%n])/1000.;
        int s=(k-2)%(n-2);
        double u=fmod(k*.6725634+i*.111733,1.),v=fmod(i*.876392,1.);
        return z[0]*(1-u)+u*((1-v)*z[s+1]+v*z[s+2]);
    }
} parent[2],tile[2][10];
string tag;
Motion g[2][10];
struct Pair {Motion f,b;};
vector<Pair> maps[10];
int pick[10],allowed,limit=256,trials=300;
long long tested=0,blocked=0,component=0,one=0,worst=0;
bool inside(int side,int mask,V p,L r) {
    for(int i=0;i<10;i++)if((mask>>i&1)&&tile[side][i].contains(p,r))return true;
    return false;
}
bool outside(int side,int mask,V p,L r) {
    for(int i=0;i<10;i++)if((mask>>i&1)&&!tile[side][i].avoids(p,r))return false;
    return true;
}
L dist(V p,V q){return max(abs(p.x-q.x),abs(p.y-q.y));}
int support[2][10][10];
bool reduced_mode=false;
int which(int s,V p,L r){
    for(int j=0;j<10;j++)if((allowed>>j&1)&&tile[s][j].contains(p,r))return j;
    return -1;
}
bool prove(int side,int omit,int m,P *x,P *y,L r){
    // The union of m disjoint balls must be mapped into m-1 slightly larger ones.
    V a[1024],b[1024];
    for(int i=0;i<m;i++){
        a[i]=center(x[i]);
        if(i)b[i]=center(y[i]);
        if(!inside(side,allowed,a[i],r))return false;
        for(int j=0;j<i;j++)if(dist(a[i],a[j])<=2*r)return false;
    }
    for(int j=0;j<m;j++)for(int i=0;i<10;i++)if(i!=omit&&(allowed>>i&1)){
        V p=g[side][i].image(a[j]);
        int use=allowed;
        if(reduced_mode)use=support[side][i][which(side,a[j],r)];
        if(outside(1-side,use,p,r))continue;
        bool ok=false;
        for(int k=1;k<m;k++)if(W(8)*m*(dist(p,b[k])+10)<=r){ok=true;break;}
        if(!ok)return false;
    }
    worst=max(worst,(long long)m);
    one+=m==1;
    return true;
}
int witness(int side,int omit,int sample){
    P a[1024],b[1024];a[0]=tile[side][omit].sample(sample);
    if(tile[side][omit].has(a[0])<=0)return 0;
    int size=1;
    for(int j=0;j<size;j++){
        int from=-1;
        if(reduced_mode){
            for(int h=0;h<10;h++)if(tile[side][h].has(a[j])>0){from=h;break;}
            if(from<0)return 0;
        }
        for(int i=0;i<10;i++)if(i!=omit&&(allowed>>i&1)){
            P y=g[side][i].apply(a[j]);
            int c=parent[1-side].has(y);
            if(c<0)continue;
            if(c==0)return 0;
            int k=0;for(;k<10;k++)if(tile[1-side][k].has(y)>0)break;
            if(k==10)return 0;
            if(reduced_mode&&!(support[side][i][from]>>k&1))continue;
            if(k==omit)return 0;
            if(!(allowed>>k&1))continue;
            P x=g[1-side][k].apply(y);
            int h=0;for(;h<size;h++)if(norm(x-a[h])<EPS*EPS)break;
            if(h==size){
                if(size>=limit)return 0;
                a[size]=x;b[size]=y;size++;
            }
        }
    }
    for(L r:{1000000LL,10000000LL,100000000LL,100000LL})
        if(prove(side,omit,size,a,b,r))return size;
    return 0;
}
