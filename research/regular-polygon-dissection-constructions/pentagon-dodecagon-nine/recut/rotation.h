#pragma once
#include "algebra.h"
long long frames=0,rot_uncertain=0;
vector<Moments> incident(const Shape &q) {
    vector<Moments> res;
    for(auto [a,b]:q) {
        Pt d=unit(b-a);
        for(auto v:{a,b})res.emplace_back(turn(q,v,d,I));
    }
    return res;
}

bool rotations(const Shape &a,const Shape &b) {
    auto aa=incident(a),bb=incident(b);
    auto n0=rot_uncertain;
    for(auto &u:aa)for(auto &v:bb)
        for(F sx:{I,-I})for(F sy:{I,-I}){
            frames++;
            auto delta=[&](Pt c,int n){
                return u.radial(c,n)-v.radial({sx*c.x,sy*c.y},n);
            };
            // The first radial moment puts the center on a line.
            F r=delta({Z,Z},1),x=delta({I,Z},1)-r,y=delta({Z,I},1)-r;
            if(!x.x && !y.x){rot_uncertain++;continue;}
            Pt p=x.x?Pt{-r*x.inv(),Z}:Pt{Z,-r*y.inv()};
            Pt d{y,-x};
            Binary sys;
            bool ok=true;
            for(int n=2;n<=4 && ok;n++)
                ok=sys.add(interpolate(n,[&](F t){return delta(p+d*t,n);}));
            if(ok)rot_uncertain++;
        }
    return n0==rot_uncertain;
}
