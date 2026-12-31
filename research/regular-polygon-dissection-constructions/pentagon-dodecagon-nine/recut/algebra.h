// Basic arithmetic and integrals on oriented polygon boundaries.
#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;

#ifndef MOD
#define MOD 60601
#endif
static_assert(MOD<65536);
struct F {
    unsigned x;
    F():x(0){}
    explicit F(unsigned z):x(z){assert(z<MOD);}
    F operator+(F a) const {auto y=x+a.x;return F(y>=MOD?y-MOD:y);}
    F operator-(F a) const {return F(x>=a.x?x-a.x:x+MOD-a.x);}
    F operator-() const {return F(x?MOD-x:0);}
    F operator*(F b) const {return F(x*b.x%MOD);}
    F& operator+=(F b) {return *this=*this+b;}
    F& operator-=(F b) {return *this=*this-b;}
    bool operator==(F a) const {return x==a.x;}
    bool operator!=(F a) const {return x!=a.x;}
    bool operator<(F a) const {return x<a.x;}
    F inv() const;
};
F Z,I(1),T(2);
F iv[MOD],root[MOD];
F F::inv() const {assert(x);return iv[x];}
F sq(F f) {return f*f;}
F binom[13][13];
void init(){
    unsigned p;cin>>p;assert(p==MOD);
    iv[1]=I;
    for(unsigned i=2;i<MOD;i++){
        iv[i]=-F(MOD/i)*iv[MOD%i];
        assert(iv[i]*F(i)==I);
    }
    for(unsigned i=1;i<MOD;i++)root[i*i%MOD]=F(i);
    for(int i=0;i<=12;i++){
        binom[i][0]=I;
        for(int j=1;j<=i;j++)binom[i][j]=binom[i-1][j-1]+binom[i-1][j];
    }
}
struct Pt{
    F x,y;
    Pt operator-(Pt z) const {return {x-z.x,y-z.y};}
    Pt operator+(Pt z) const {return {x+z.x,y+z.y};}
    Pt operator*(F a) const {return {x*a,y*a};}
    F norm() const {return x*x+y*y;}
    bool operator<(Pt z) const {return x==z.x?y<z.y:x<z.x;}
    bool operator==(Pt z) const {return x==z.x && y==z.y;}
};
F dot(Pt a,Pt b){return a.x*b.x+a.y*b.y;}
F det(Pt a,Pt b){return a.x*b.y-a.y*b.x;}
using Edge=pair<Pt,Pt>;
using Shape=vector<Edge>;
Pt unit(Pt a) {
    F b=root[a.norm().x];
    assert(b.x);
    return a*b.inv();
}
Shape turn(const Shape& q,Pt o,Pt e,F sign) {
    Shape a;
    auto act=[&](Pt p)->Pt{return {dot(e,p-o),sign*det(e,p-o)};};
    for(auto &t:q) {
        Pt x=act(t.first),y=act(t.second);
        a.emplace_back(sign==I?Edge{x,y}:Edge{y,x});
    }
    sort(a.begin(),a.end());
    return a;
}

Shape read_shape(){
    int n;cin>>n;
    assert(n>=3 && n<=30);
    Shape a;
    for(int j=0;j<n;j++){
        unsigned x,y,u,v;cin>>x>>y>>u>>v;
        a.push_back({{F(x),F(y)},{F(u),F(v)}});
    }
    assert(cin);
    return a;
}

constexpr int DEG=8;
struct Moments {
    F M[DEG+1][DEG+1]; // normalized integrals of x^i y^j
    Moments(const Shape &q,int deg=DEG) {
        for(auto [a,b]:q){
            F weight=det(a,b);
            F A[DEG+1][DEG+1]{},B[DEG+1][DEG+1]{};
            A[0][0]=B[0][0]=I;
            for(int i=1;i<=deg;i++)
                for(int j=0;j<=i;j++){
                    A[i][j]=A[i-1][j]*a.y;
                    B[i][j]=B[i-1][j]*b.y;
                    if(j){
                        A[i][j]+=A[i-1][j-1]*a.x;
                        B[i][j]+=B[i-1][j-1]*b.x;
                    }
                }
            for(int k=0;k<=deg;k++)for(int i=0;i<=k;i++)
                for(int x=0;x<=i;x++)for(int y=0;y<=k-i;y++)
                    M[x+y][k-x-y]+=weight*A[i][x]*B[k-i][y];
        }
        F w=T*M[0][0].inv();
        for(int k=0;k<=deg;k++)for(int j=0;j<=k;j++)
            M[j][k-j]=M[j][k-j]*w*(binom[k][j]*F((k+1)*(k+2))).inv();
        assert(M[0][0]==I);
    }
    F linear(F a,F b,F c,int n) const {
        F x[9],y[9],z[9],res;
        x[0]=y[0]=z[0]=I;
        for(int i=1;i<=n;i++) {
            x[i]=x[i-1]*a;y[i]=y[i-1]*b;z[i]=z[i-1]*c;
        }
        for(int i=0;i<=n;i++)for(int j=0;i+j<=n;j++)
            res+=binom[n][i]*binom[n-i][j]*x[i]*y[j]*z[n-i-j]*M[i][j];
        return res;
    }
    F radial(Pt c,int n) const {
        F x[5],y[5],r;
        x[0]=y[0]=I;
        for(int k=1;k<=n;k++) {
            x[k]=x[k-1]*(-T*c.x);
            y[k]=y[k-1]*(-T*c.y);
        }
        for(int i=0;i<=n;i++)for(int j=0;i+j<=n;j++){
            int t=n-i-j; F h;
            for(int k=0;k<=t;k++)h+=binom[t][k]*M[i+2*k][j+2*(t-k)];
            r+=binom[n][i]*binom[n-i][j]*x[i]*y[j]*h;
        }
        return r;
    }
};

using Poly=vector<F>;
void trim(Poly &p){
    while(!p.empty()&&!p.back().x)p.pop_back();
}
Poly gcd1(Poly a,Poly b) {
    trim(a);trim(b);
    while(b.size()){
        while(a.size()>=b.size()){
            F r=a.back()*b.back().inv();
            for(unsigned i=0;i<b.size();i++)a[i+a.size()-b.size()]-=b[i]*r;
            trim(a);
        }
        swap(a,b);
    }
    return a;
}
// Homogeneous binary forms. Check (1,z) and keep track of (0,1).
struct Binary {
    bool infinity=true;
    Poly common;
    bool add(Poly a) {
        if(a.back().x)infinity=false;
        common=gcd1(common,a);
        return infinity || common.size()!=1;
    }
};
template<class Fn>
Poly interpolate(int n,Fn f) {
    Poly p(n+1),g(n+1);g[0]=I;
    for(int i=0;i<=n;i++){
        F v,w;
        for(int j=n;j>=0;j--) {
            v=v*F(i)+p[j];w=w*F(i)+g[j];
        }
        F h=(f(F(i))-v)*w.inv();
        for(int j=0;j<=n;j++)p[j]+=h*g[j];
        for(int j=n;j>=0;j--)g[j]=(j?g[j-1]:Z)-F(i)*g[j];
    }
    return p;
}
