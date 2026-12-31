#pragma once
#include "axes.h"
// Three homogeneous variables. Fixed axis: (scale, height of A, height of B).
// Direct flags only: (nx,ny, height of B relative to A).
using V3=array<F,3>;
V3 add(V3 a,V3 b,F f) {
    for(int i=0;i<3;i++)a[i]+=b[i]*f;
    return a;
}
F dot3(V3 a,V3 b) {
    return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
}
struct Flag {
    Pt d;
    V3 level;
    int weight;
};
struct Solver {
    vector<Flag> f;
    bool direct;
    int left[4]={};
    Solver(const Shape&a,const Shape&b,O q,O r,bool direct):direct(direct) {
        Pt N={I-r.a.x,-r.a.y};
        if(N==Pt{})N={Z,I};
        for(int side:{0,1})for(auto [x,y]:side?b:a) {
            if(side){x=q.act(x);y=q.act(y);}
            Pt d=axis(y-x);
            for(int end:{0,1}) {
                Pt v=end?y:x;
                int w=(end?-1:1)*(side?(q.s==I?-1:1):1);
                if(direct)f.push_back({d,{v.x,v.y,F(side)},w});
                else {
                    V3 row{dot(N,v),F(1-side),F(side)};
                    f.push_back({d,row,w});
                    for(auto &i:row)i=-i;
                    f.push_back({axis(r.act(d)),row,-w});
                }
            }
        }
    }
    void dfs(const vector<V3>& basis) {
        bool valid=false;
        for(auto v:basis)if(v[0].x||(direct&&v[1].x))valid=true;
        if(!valid)return;
        // Group flags by direction and common restricted linear form.
        map<pair<Pt,V3>,pair<int,int>> groups;
        for(int i=0;i<(int)f.size();i++){
            V3 v{};
            for(int j=0;j<(int)basis.size();j++)v[j]=dot3(f[i].level,basis[j]);
            auto &h=groups[{f[i].d,v}];
            h.first+=f[i].weight;
            h.second=i;
        }
        for(auto &[g,h]:groups)if(h.first!=0){
            for(auto &[k,l]:groups)if(k.first==g.first && l.first*h.first<0){
                V3 w=add(g.second,k.second,-I);
                int j=0;while(!w[j].x)j++;
                vector<V3> sub;
                for(int i=0;i<(int)basis.size();i++)if(i!=j)
                    sub.push_back(add(basis[i],basis[j],-w[i]*w[j].inv()));
                dfs(sub);
            }
            return;
        }
        left[basis.size()]++;
    }
    bool solve() {
        dfs({{I,Z,Z},{Z,I,Z},{Z,Z,I}});
        return left[1]+left[2]+left[3]==0;
    }
};
bool folded(const Shape&a,const Shape&b,const string& key) {
    auto A=flux(a),B=flux(b);
    if(mirrors(A).size()&&mirrors(B).size())return false;
    bool ok=true;
    for(auto &[q,r]:cross_maps(A,B)) {
        bool free=r.empty();
        if(free) {
            set<O> axes;
            Shape both=a;
            for(auto [x,y]:b)both.emplace_back(q.act(x),q.act(y));
            for(auto [x,y]:both)for(auto [v,w]:both)
                for(F s:{I,-I})axes.insert(match(axis(y-x),axis(w-v)*s,-I));
            r.assign(axes.begin(),axes.end());
            r.push_back({{I,Z},I});
        }
        for(auto h:r){
            bool direct=h.s==I;
            Solver test(a,b,q,h,direct);
            if(!test.solve()){
                ok=false;
                cerr<<key<<" "<<(direct?"direct":free?"free":"fixed")<<" "<<test.left[1]<<" "<<test.left[2]<<" "<<test.left[3]<<endl;
            }
        }
    }
    return ok;
}
