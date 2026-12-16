// R11: nonhorizontal extension of R10 physical interval propagation.
// Exact outward integer intervals (unit d, scale 2^24); finite phase bands.
#define WILD11_FLUX_LIBRARY
#include "flux_shift.cpp"
using Set=vector<R>;
static Set one(R r){if(r.l<r.h)return {r};return {};}
static Set norm(Set a){
    sort(a.begin(),a.end(),[](R x,R y){return x.l<y.l||(x.l==y.l&&x.h<y.h);});
    Set b;for(auto r:a)if(r.l<r.h){if(!b.empty()&&r.l<=b.back().h)b.back().h=max(b.back().h,r.h);else b.push_back(r);}return b;
}
static Set uni(Set a,Set const& b){a.insert(a.end(),b.begin(),b.end());return norm(move(a));}
static Set inter(Set const&a,Set const&b){Set z;for(auto x:a)for(auto y:b){R r=cap(x,y);if(r.l<r.h)z.push_back(r);}return norm(move(z));}
static Set diff(Set a,Set const&b){for(auto y:b){Set z;for(auto x:a){if(x.h<=y.l||y.h<=x.l){z.push_back(x);continue;}if(x.l<y.l)z.push_back({x.l,y.l});if(y.h<x.h)z.push_back({y.h,x.h});}a=move(z);}return a;}
static Set outshift(Set const&a,R r){Set z;for(auto x:a)z.push_back(add(x,r));return norm(move(z));}
static Set inshift(Set const&a,R r){Set z;for(auto x:a)if(x.l+r.h<x.h+r.l)z.push_back({x.l+r.h,x.h+r.l});return norm(move(z));}
static bool same(Set const&a,Set const&b){if(a.size()!=b.size())return false;for(size_t i=0;i<a.size();i++)if(a[i].l!=b[i].l||a[i].h!=b[i].h)return false;return true;}
static I length(Set const&a){I s=0;for(auto r:a)s+=r.h-r.l;return s;}
struct Slice{Set in,out;};
struct Work {
    long long boxes=0,center=0,vert=0,shift=0,cover=0,hole=0,collision=0,
              separator=0,lostflux=0,leaves=0,limited=0;
};
struct Fiber {
    const Cover& c; R ch,cs,r[3]; Work &st;
    struct Slot{Slice p,q;R y;array<int,3> dest;array<Set,3>E,Et,Fs,Ft;};
    vector<R> blocked[3],forced[3];
    Fiber(const Cover& c_,R ch_,R cs_,const R (&rr)[3],Work& s):c(c_),ch(ch_),cs(cs_),st(s){copy(rr,rr+3,r);}
    Slice hex(R y)const{
        R Y=sub(y,ch);
        R lo{-c.bound,-c.bound},hi{c.bound,c.bound};
        bool inner=true;
        for(Pt n:c.hn){
            if(n.x.h<0)n=opp(n);
            if(n.x.l<=0){inner=false;continue;}
            R ny=mul(n.y,Y);
            lo=mx(lo,divi(sub(neg(c.C),ny),n.x));
            hi=mn(hi,divi(sub(c.C,ny),n.x));
        }
        return {inner?one({lo.h,hi.l}):Set{},one({lo.l,hi.h})};
    }
    Slice square(R y)const{
        R Y=sub(y,cs);
        R U=c.g.U,K=c.g.K, W0=c.W0;
        R ky=mul(K,Y),uy=mul(U,Y);
        R lo=mx(divi(sub(neg(W0),ky),U),divi(add(neg(W0),uy),K));
        R hi=mn(divi(sub(W0,ky),U),divi(add(W0,uy),K));
        return {one({lo.h,hi.l}),one({lo.l,hi.h})};
    }
    bool test(I t,int steps){
        R band{t-1,t+1}; assert(band.l>0&&band.h<Q/2);
        int L=cei((W)max({ab(ch).h+c.g.x.h,ab(cs).h+c.g.H.h})+3*Q,Q);
        auto idx=[L](int j,int s){return 2*(j+L)+(s==1);};
        vector<Slot> a(4*L+2);
        for(int j=-L;j<=L;j++)for(int s:{-1,1}){
           int i=idx(j,s);auto &z=a[i];
           z.y=add(val(j),band);if(s<0)z.y=neg(z.y);z.p=hex(z.y);z.q=square(z.y);
           z.dest={i,(j+s>=-L&&j+s<=L)?idx(j+s,s):-1,idx(j,-s)};
        }
        for(auto &z:a)for(int i=0;i<3;i++)if(z.dest[i]>=0)
           z.E[i]=inter(z.p.out,outshift(a[z.dest[i]].q.out,neg(r[i])));
        // Bound each sign of R8 cumulative flux at the band's central phase.
        vector<pair<I,I>> d(2*L+1);
        I totlo=0,tothi=0;
        for(int j=-L;j<=L;j++){
           I y=j*Q+t; R yp{y,y},ym{-y,-y};
           R pp=c.g.hex(ab(sub(yp,ch))),pm=c.g.hex(ab(sub(ym,ch)));
           R qp=c.g.square(ab(sub(yp,cs))),qm=c.g.square(ab(sub(ym,cs)));
           d[j+L]={pp.l+pm.l-qp.h-qm.h,pp.h+pm.h-qp.l-qm.l};
           totlo+=d[j+L].first;tothi+=d[j+L].second;
        }
        if(totlo>0||tothi<0){++st.lostflux;return true;}
        I prelo=0,prehi=0,suflo=totlo,sufhi=tothi;
        vector<pair<I,I>> loads(2*L);
        for(int j=-L;j<L;j++){
           auto [l,h]=d[j+L];prelo+=l;prehi+=h;suflo-=l;sufhi-=h;
           loads[j+L]={max(prelo,-sufhi),-min(prehi,-suflo)};
        }
        for(int step=0;step<=steps;step++){
            for(auto &z:a)for(int i=0;i<3;i++)z.Et[i].clear();
            for(auto &z:a)for(int i=0;i<3;i++)if(z.dest[i]>=0){
                auto &w=a[z.dest[i]];
                w.Et[i]=inter(w.q.out,outshift(z.E[i],r[i]));
            }
            for(int j=-L;j<L;j++){
                auto [ap,bm]=loads[j+L];
                if(ap>min(length(a[idx(j,1)].E[1]),length(a[idx(j+1,1)].Et[1])) ||
                   bm>min(length(a[idx(j+1,-1)].E[1]),length(a[idx(j,-1)].Et[1]))){
                    ++st.lostflux;return true;
                }
            }
            for(auto &z:a){
                if(!diff(z.p.in,uni(uni(z.E[0],z.E[1]),z.E[2])).empty()||
                   !diff(z.q.in,uni(uni(z.Et[0],z.Et[1]),z.Et[2])).empty()){
                    ++st.hole;return true;
                }
            }
            for(auto &z:a)for(int i=0;i<3;i++){
                int j=(i+1)%3,k=(i+2)%3;
                z.Fs[i]=uni(z.Fs[i],diff(z.p.in,uni(z.E[j],z.E[k])));
                z.Ft[i]=uni(z.Ft[i],diff(z.q.in,uni(z.Et[j],z.Et[k])));
            }
            for(auto &z:a)for(int i=0;i<3;i++)if(z.dest[i]>=0){
                auto &w=a[z.dest[i]];
                z.Fs[i]=uni(z.Fs[i],inshift(w.Ft[i],neg(r[i])));
                w.Ft[i]=uni(w.Ft[i],inshift(z.Fs[i],r[i]));
            }
            for(auto &z:a)for(int i=0;i<3;i++)for(int j=i+1;j<3;j++){
                if(!inter(z.Fs[i],z.Fs[j]).empty()||!inter(z.Ft[i],z.Ft[j]).empty()){
                    ++st.collision;return true;
                }
            }
            bool changed=false;
            for(auto &z:a)for(int i=0;i<3;i++)if(z.dest[i]>=0){
                int j=(i+1)%3,k=(i+2)%3;auto &w=a[z.dest[i]];
                Set forbidden=uni(uni(z.Fs[j],z.Fs[k]),inshift(uni(w.Ft[j],w.Ft[k]),neg(r[i])));
                Set e=diff(z.E[i],forbidden);
                if(!same(e,z.E[i])){changed=true;z.E[i]=move(e);}
            }
            if(!changed||step==steps)break;
        }
        for(auto &z:a)for(int i=0;i<3;i++){
            if(!z.Fs[i].empty())forced[i].push_back(z.y);
            if(z.E[i].empty()&&!z.p.in.empty())blocked[i].push_back(z.y);
        }
        for(int i=0;i<3;i++)if(!forced[i].empty()){
            I lo=INT64_MAX,hi=INT64_MIN;
            for(auto y:forced[i]){lo=min(lo,y.h);hi=max(hi,y.l);}
            for(auto y:blocked[i])if(lo<y.l&&hi>y.h){++st.separator;return true;}
        }
        return false;
    }
};
struct Cache {
    const Cover& c; vector<R> iv[3];
    Cache(const Cover& c_,R ch,R cs):c(c_){
         R dy[3]={sub(ch,cs),add(sub(ch,cs),val(1)),sub(neg(ch),cs)};
         for(int i=0;i<3;i++){
             for(Pt p:c.hp)iv[i].push_back(c.fromH(p,dy[i],i==2));
             for(Pt p:c.qp)iv[i].push_back(c.fromQ(p,dy[i],i==2));
         }
    }
    bool prune(R (&r)[3])const{
         Mask all=(Mask(1)<<c.n)-1,poss[3]={},own[3]={};
         for(int i=0;i<3;i++)for(int j=0;j<c.n;j++){
             R t=cap(iv[i][j],r[i]);if(t.l<=t.h)poss[i]|=Mask(1)<<j;
         }
         for(int pass=0;pass<16;pass++){
             Mask old[3]={poss[0],poss[1],poss[2]};R olds[3]={r[0],r[1],r[2]};
             if((poss[0]|poss[1]|poss[2])!=all)return true;
             for(int i=0;i<3;i++){
                 own[i]|=poss[i]&~(poss[(i+1)%3]|poss[(i+2)%3]);
                 if((own[i]&poss[i])!=own[i])return true;
                 for(Mask pair:c.incompatible[i])if(pair&own[i]){
                     if((pair&own[i])==pair)return true;
                     poss[i]&=~(pair&~own[i]);
                 }
                 for(int j=0;j<c.n;j++)if((own[i]>>j)&1){
                     r[i]=cap(r[i],iv[i][j]);if(r[i].l>r[i].h)return true;
                 }
                 for(int j=0;j<c.n;j++)if((poss[i]>>j)&1){
                     R t=cap(r[i],iv[i][j]);if(t.l>t.h)poss[i]&=~(Mask(1)<<j);
                 }
             }
             bool done=true;
             for(int i=0;i<3;i++)if(old[i]!=poss[i]||olds[i].l!=r[i].l||olds[i].h!=r[i].h)done=false;
             if(done)break;
         }
         return false;
    }
};
struct Node{R c,e,r[3];};
int main(int argc,char**argv){
    if(argc!=7&&argc!=8){cerr<<"usage: fiber_refine centers-or-residual.csv P Q k resolution budget [extra_bands]\n";return 2;}
    ifstream f(argv[1]);if(!f)return 2;
    I P0=atoll(argv[2]),Q0=atoll(argv[3]);int k0=atoi(argv[4]),res=atoi(argv[5]);
    long long budget=atoll(argv[6]);
    int bands=argc==8?atoi(argv[7]):8;
    if(P0<=0||Q0<=0||k0<=0||res<4||res>(1<<18)||budget<1||bands<8||bands>128||bands%2)return 2;
    string line;
    const string header="family,P,Q,J,Y,k,hex_phase_sign,hex_sign,square_sign,c_lo,c_hi,e_lo,e_hi";
    const string added=",r0_l,r0_h,r1_l,r1_h,r2_l,r2_h";
    if(!getline(f,line)||(line!=header&&line!=header+added))return 2;
    bool resume=line==header+added;
    cout<<header<<added<<'\n';
    Work st;long long input=0;
    while(getline(f,line)){
        replace(line.begin(),line.end(),',',' ');istringstream f0(line);int fam,J,Y,k,phase,sh,ss;I P,den;Node a;
        if(!(f0>>fam>>P>>den>>J>>Y>>k>>phase>>sh>>ss>>a.c.l>>a.c.h>>a.e.l>>a.e.h))return 2;
        if(P!=P0||den!=Q0||k!=k0)continue;
        ++input;Geometry g(fam,P,den,J,Y,k);Cover c(g,phase);
        if(fam==1)return 2;
        if(resume){for(R& r:a.r)if(!(f0>>r.l>>r.h)||r.l>r.h)return 2;}
        else for(R& r:a.r)r={-c.bound,c.bound};
        vector<Node> todo{a};
        auto emit=[&](const Node& n){
            cout<<fam<<','<<P<<','<<den<<','<<J<<','<<Y<<','<<k<<','<<phase<<','<<sh<<','<<ss<<','
                <<n.c.l<<','<<n.c.h<<','<<n.e.l<<','<<n.e.h;
            for(R r:n.r)cout<<','<<r.l<<','<<r.h;
            cout<<'\n';
        };
        while(!todo.empty()){
            Node n=todo.back();todo.pop_back();
            if(st.boxes>=budget){emit(n);++st.limited;continue;}
            ++st.boxes;R ch,cs;
            if(!g.centers(n.c,n.e,sh,ss,ch,cs)){++st.center;continue;}
            ShiftBox z{n.r[1],{},{}};
            Result q=possible;
            for(I t:{Q/4,Q/8,3*Q/8,I(0),Q/2}){q=flux(g,c,ch,cs,t,z,true);if(q!=possible)break;}
            if(q==vertical){++st.vert;continue;}
            if(q==disjoint){++st.shift;continue;}
            n.r[1]=z.a;
            Cache cache(c,ch,cs);
            if(cache.prune(n.r)){++st.cover;continue;}
            Fiber fib(c,ch,cs,n.r,st);bool bad=false;
            for(int j:{4,3,5,2,6,1,7,0}){
                I t=(2*j+1)*Q/32;
                if(fib.test(t,8)){bad=true;break;}
            }
            if(!bad&&bands>8)for(int i=0;i<bands;i++){
                int j=(i%2==0)?bands/2+i/2:bands/2-1-i/2;I t=(2*j+1)*Q/(4*bands);
                if(fib.test(t,8)){bad=true;break;}
            }
            if(bad)continue;
            Node m=n; R* nr[5]={&n.c,&n.e,&n.r[0],&n.r[1],&n.r[2]};
            R* mr[5]={&m.c,&m.e,&m.r[0],&m.r[1],&m.r[2]};
            int k=0;auto width=[&](int j){return nr[j]->h-nr[j]->l;};
            for(int j=1;j<5;j++)if(width(j)>width(k))k=j;
            if(width(k)<=Q/res){emit(n);++st.leaves;continue;}
            I mid=(nr[k]->l+nr[k]->h)/2;nr[k]->h=mid;mr[k]->l=mid;
            todo.push_back(n);todo.push_back(m);
        }
    }
    cerr<<"FIBER "<<P0<<'/'<<Q0<<" k="<<k0<<" res="<<res<<" input="<<input<<" boxes="<<st.boxes
        <<" center="<<st.center<<" vertical="<<st.vert<<" shift="<<st.shift<<" cover="<<st.cover
        <<" hole="<<st.hole<<" collision="<<st.collision<<" separator="<<st.separator
        <<" lostflux="<<st.lostflux<<" leaves="<<st.leaves<<" limited="<<st.limited<<"\n";
    return input>0?0:2;
}
