// Outward-integer two-center vertex/edge sample certificate checker.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <array>
#include <numeric>
using I=std::int64_t;
using W=__int128_t;
using Mask=__uint128_t;
constexpr I Q=1LL<<20;
struct Aff {I bl,bh,al,ah;};
struct Bounds {std::vector<Aff> lo,hi;};
using Table=std::vector<std::array<Bounds,3>>;
struct Edge {I p; int id; bool start;};
struct Interval {I lo,hi;int id;};
struct Box {I sl,sh,el,eh;};
I fl(W x){ W y=x/Q; if(x%Q<0) --y; return static_cast<I>(y); }
I ce(W x){return -fl(-x);}
I mn(Aff f,I lo,I hi) {
    return f.bl+fl(std::min({W(f.al)*lo,W(f.al)*hi,W(f.ah)*lo,W(f.ah)*hi}));
}
I mx(Aff f,I lo,I hi) {
    return f.bh+ce(std::max({W(f.al)*lo,W(f.al)*hi,W(f.ah)*lo,W(f.ah)*hi}));
}
int pop(Mask m){return __builtin_popcountll(std::uint64_t(m))
                     +__builtin_popcountll(std::uint64_t(m>>64));}
std::vector<Mask> masks(const std::vector<Interval>& in) {
    std::vector<Edge> ev;ev.reserve(2*in.size());
    for(const auto& v:in){ev.push_back({v.lo,v.id,true});ev.push_back({v.hi,v.id,false});}
    std::sort(ev.begin(),ev.end(),[](Edge x,Edge y){return x.p<y.p;});
    std::vector<Mask> all,out;
    Mask active=0;
    for(std::size_t k=0;k<ev.size();){
        std::size_t j=k;bool any=false;
        for(;j<ev.size() && ev[j].p==ev[k].p;++j){
            if(ev[j].start){active|=Mask(1)<<ev[j].id;any=true;}
        }
        if(any)all.push_back(active); // closed endpoints: remove ends afterward
        for(std::size_t l=k;l<j;++l)if(!ev[l].start)active&=~(Mask(1)<<ev[l].id);
        k=j;
    }
    std::sort(all.begin(),all.end(),[](Mask a,Mask b){
        int x=pop(a),y=pop(b);
        return x>y || (x==y && a<b);
    });
    for(Mask m:all){
        bool contained=false;
        for(Mask n:out)if((n&m)==m){contained=true;break;}
        if(!contained)out.push_back(m);
    }
    if(out.empty())out.push_back(0);
    return out;
}
bool pass(const Table& tbl,Box u) {
    std::array<std::vector<Interval>,3> possible;
    for(int j=0;j<int(tbl.size());++j){
        bool any=false;
        for(int i=0;i<3;++i){
            I lo=(i<2?u.sl:u.el),hi=(i<2?u.sh:u.eh);
            assert(!tbl[j][i].lo.empty()&&!tbl[j][i].hi.empty());
            I L=mn(tbl[j][i].lo[0],lo,hi),R=mx(tbl[j][i].hi[0],lo,hi);
            for(auto f:tbl[j][i].lo)L=std::max(L,mn(f,lo,hi));
            for(auto f:tbl[j][i].hi)R=std::min(R,mx(f,lo,hi));
            if(L<=R){possible[i].push_back({L,R,j});any=true;}
        }
        if(!any)return false;
    }
    std::array<std::vector<Mask>,3> ms;
    for(int i=0;i<3;++i)ms[i]=masks(possible[i]);
    std::sort(ms.begin(),ms.end(),[](const auto& a,const auto& b){return a.size()<b.size();});
    const Mask full=tbl.size()==128 ? ~Mask(0) : ((Mask(1)<<tbl.size())-1);
    Mask b_all=0,c_all=0;
    for(auto m:ms[1])b_all|=m;
    for(auto m:ms[2])c_all|=m;
    for(auto x:ms[0]){
        if((x|b_all|c_all)!=full)continue;
        for(auto y:ms[1]){
            Mask need=full&~(x|y);
            if((need&c_all)!=need)continue;
            for(auto z:ms[2])if((z&need)==need)return true;
        }
    }
    return false;
}

struct ShapeBounds {I xlo,xhi,hlo,hhi,ulo,vlo,qlo,qhi,sl,sh,el,eh,rt,rs,mt,ms,shoulder;};
bool contract(Box& o,const ShapeBounds& b){
    // Every scalar has units Q. Lower input constants are rounded down and
    // upper constants up. All strict tests use conservative endpoints.
    const I k0=std::max(b.xhi,b.hhi+o.sh);
    const I e0lo=b.hlo-b.xhi-o.sh,e0hi=b.hhi-b.xlo-o.sl;
    o.el=std::max(o.el,o.sl-k0-std::max(-b.vlo,b.qhi-b.hlo+o.sh+Q));
    o.eh=std::min(o.eh,std::min(o.sh+Q,-o.sl));
    if (b.vlo+e0lo-Q>b.rt && b.qlo-Q>b.rt)
        o.el=std::max(o.el,b.hlo-Q-k0-b.rt);
    if (b.vlo-Q>b.rs && b.qlo-e0hi-Q>b.rs)
        o.el=std::max(o.el,o.sl+b.xlo-Q-k0-b.rs);
    if (b.hlo-b.xhi+o.sl>b.mt)
        o.eh=std::min(o.eh,b.mt-b.qlo-o.sl);
    if (b.xlo-b.hhi-Q-o.sh>b.ms)
        o.eh=std::min(o.eh,b.ms-b.vlo+o.sh+Q);
    const I need=b.shoulder-e0hi;
    if (need>0)o.el=std::max(o.el,need-b.hhi+b.ulo);
    return o.sl<=o.sh&&o.el<=o.eh;
}

int main(){
    std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
    int J,Y,K,n,budget;
    while(std::cin>>J>>Y>>K>>n>>budget){
        assert(n>0&&n<=128&&budget>0);
        ShapeBounds b;
        std::cin>>b.xlo>>b.xhi>>b.hlo>>b.hhi>>b.ulo>>b.vlo>>b.qlo>>b.qhi>>b.sl>>b.sh>>b.el>>b.eh>>b.rt>>b.rs>>b.mt>>b.ms>>b.shoulder;
        Table tbl(n);
        for(auto& row:tbl)for(auto& label:row)for(auto* v:{&label.lo,&label.hi}){
            int k;std::cin>>k;assert(k>0);v->resize(k);
            for(auto& a:*v)std::cin>>a.bl>>a.bh>>a.al>>a.ah;
        }
        assert(bool(std::cin));
        std::vector<Box> todo{{b.sl,b.sh,b.el,b.eh}};
        int seen=0,rejected=0,resolution=0;
        while(!todo.empty()&&seen<budget){
            Box u=todo.back();todo.pop_back();++seen;
            if(!contract(u,b) || !pass(tbl,u)){++rejected;continue;}
            const I sw=u.sh-u.sl,ew=u.eh-u.el;
            if(std::max(sw,ew)<=Q/128){++resolution;break;}
            if(sw>=ew){
                I mid=u.sl+sw/2;
                todo.push_back({u.sl,mid,u.el,u.eh});todo.push_back({mid,u.sh,u.el,u.eh});
            } else {
                I mid=u.el+ew/2;
                todo.push_back({u.sl,u.sh,u.el,mid});todo.push_back({u.sl,u.sh,mid,u.eh});
            }
        }
        assert(seen+int(todo.size())==2*(rejected+resolution+int(todo.size()))-1);
        std::cout<<J<<' '<<Y<<' '<<K<<' '<<n<<' '<<seen<<' '<<rejected<<' '
                 <<resolution<<' '<<todo.size()<<std::endl;
    }
}
