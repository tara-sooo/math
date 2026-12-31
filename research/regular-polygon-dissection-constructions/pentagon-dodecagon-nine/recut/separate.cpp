// On at least one side, the two pieces are prescribed connected components.
#include "axes.h"

F twice(const Shape &a) {
    F w;
    for(auto [x,y]:a)w+=det(x,y);
    return w;
}
Flux moved(const Flux &a,O q) {
    Flux b;
    for(auto [d,x]:a)b[axis(q.act(d))]=q.act(x)*q.s;
    return b;
}
set<O> orientations(const Shape &a,const Shape &t) {
    set<O> out;
    for(auto [x,y]:a)for(auto [u,v]:t)
        for(F s:{I,-I})for(F k:{I,-I})
            out.insert(match(axis(y-x),axis(v-u)*k,s));
    return out;
}
F central(const Moments &m,Pt d,int j) {
    F c=-d.x*m.M[1][0]-d.y*m.M[0][1];
    return m.linear(d.x,d.y,c,j);
}
Pt pull(O q,Pt d){return {dot(q.a,d),q.s*det(q.a,d)};}
long long aligned=0,undecided=0;
bool check(const Shape &a,const Shape &b,const Shape &t) {
    F p=twice(a)*twice(t).inv(),q=twice(b)*twice(t).inv();
    assert(p.x&&q.x&&p+q==I);
    Moments A(a,3),B(b,3),C(t,3);
    auto fa=flux(a),fb=flux(b),fc=flux(t);
    map<Flux,vector<O>> look;
    for(auto x:orientations(a,t))look[moved(fa,x)].push_back(x);
    auto prev=undecided;
    for(auto y:orientations(b,t)) {
        Flux f=fc;
        for(auto [d,w]:moved(fb,y))f[d]=f[d]-w;
        clean(f);
        auto it=look.find(f);
        if(it==look.end())continue;
        for(auto x:it->second) {
            aligned++;
            bool ok=true;
            for(Pt d:{Pt{I,Z},Pt{Z,I},Pt{I,I},Pt{I,-I}}){
                auto diff=[&](int k){
                    return central(C,d,k)-p*central(A,pull(x,d),k)-q*central(B,pull(y,d),k);
                };
                F v=diff(2)*(p*q).inv();
                F w=F(3)*(central(A,pull(x,d),2)-central(B,pull(y,d),2))+(q-p)*v;
                if(sq(diff(3))!=v*sq(p*q*w)){ok=false;break;}
            }
            if(ok)undecided++;
        }
    }
    return prev==undecided;
}
int main(){
    init();string key;int m,n,all=0,left=0;
    while(cin>>key>>m>>n) {
        assert(max(m,n)==2);
        auto a=read_shape(),b=read_shape(),t=read_shape();
        all++;
        if(!check(a,b,t)){cout<<key<<endl;left++;}
    }
    assert(cin.eof());
    cerr<<"separate "<<all<<" flux matches "<<aligned<<" undecided "<<undecided
        <<" unresolved records "<<left<<endl;
    return left?1:0;
}
