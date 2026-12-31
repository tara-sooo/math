#pragma once
#include "algebra.h"
Pt rev(Pt a){return {-a.y,a.x};}
Pt axis(Pt a){
    Pt b=unit(a);
    return min(b,b*(-I));
}
struct O {
    Pt a;
    F s;
    Pt act(Pt p) const{return a*p.x+rev(a)*(s*p.y);}
    bool operator<(const O &r) const {return a==r.a?s<r.s:a<r.a;}
};
O match(Pt x,Pt y,F s) {
    return {(y*x.x-rev(y)*(s*x.y))*x.norm().inv(),s};
}
using Flux=map<Pt,Pt>;
void clean(Flux &a){
    for(auto i=a.begin();i!=a.end();)
        if(i->second==Pt{})i=a.erase(i);
        else i++;
}
Flux flux(const Shape &q) {
    Flux a;
    for(auto [x,y]:q){
        Pt z=y-x,d=axis(z);
        a[d]=a[d]+z;
    }
    clean(a);
    return a;
}
vector<O> mirrors(const Flux &q) {
    vector<O> out;
    assert(!q.empty());
    Pt z=q.begin()->second;
    for(auto [d,w]:q) {
        if(w.norm()!=z.norm())continue;
        O r=match(z,w,-I);
        bool ok=true;
        for(auto [e,x]:q) {
            auto h=q.find(axis(r.act(e)));
            if(h==q.end()||!(h->second==r.act(x))){ok=false;break;}
        }
        if(ok)out.push_back(r);
    }
    return out;
}
vector<pair<O,vector<O>>> cross_maps(const Flux &a,const Flux &b) {
    set<O> candidates;
    for(auto [d1,z]:a)for(auto [d2,w]:b)
        for(F h:{I,-I})for(F k:{I,-I})
            candidates.insert(match(d2,d1*k,h));
    vector<pair<O,vector<O>>> out;
    for(auto p:candidates) {
        Flux diff=a;
        for(auto [d,x]:b){
            Pt e=axis(p.act(d));
            diff[e]=diff[e]-p.act(x)*p.s;
        }
        clean(diff);
        if(diff.empty()){out.push_back({p,{}});continue;}
        auto r=mirrors(diff);
        if(r.size())out.push_back({p,r});
    }
    return out;
}
