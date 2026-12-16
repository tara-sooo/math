// R11: certified sampled overlap cuts for the positive/negative R8 flux.
// The pinned R8 file retains its v1 implementation and is unmodified.
#define main r8_baseline_main
#include "../round-08/level_cover.cpp"
#undef main

struct Cut {
    I t=0, required=0, bound=0;
    int j=0, sign=0;
};
struct ShiftBox {
    R a;
    Cut lo, hi;
};
enum Result { possible, vertical, disjoint };
struct Counts {
    long long tested=0, no_centers=0, vertical=0, disjoint=0,
              no_point_cover=0, leaves=0;
    void add(const Counts& b) {
        tested+=b.tested;no_centers+=b.no_centers;vertical+=b.vertical;
        disjoint+=b.disjoint;no_point_cover+=b.no_point_cover;leaves+=b.leaves;
    }
};
static R source_slice(const Cover& c,R y,R cy) {
    return neg(c.fromQ({val(0),y},cy,0));
}
static R target_slice(const Cover& c,R y,R cy) {
    return c.fromH({val(0),y},neg(cy),0);
}
static bool impose(const Cover& c,R ch,R cs,I t,int j,int sign,I m,ShiftBox& b) {
    assert(m>0 && (sign==1 || sign==-1));
    I y=(sign>0 ? j*Q+t : -((j+1)*Q+t));
    R p=source_slice(c,{y,y},ch), q=target_slice(c,{y+Q,y+Q},cs);
    // Necessity for an overlap of length at least m (all units scaled Q).
    I l=q.l-p.h+m, h=q.h-p.l-m;
    if(l>b.a.l){b.a.l=l;b.lo={t,m,l,j,sign};}
    if(h<b.a.h){b.a.h=h;b.hi={t,m,h,j,sign};}
    return b.a.l<=b.a.h;
}
static Result flux(const Geometry& g,const Cover& c,R ch,R cs,I t,
                   ShiftBox& b,bool use_shifts) {
    int L=cei((W)max({ab(ch).h+g.x.h,ab(cs).h+g.H.h})+2*Q,Q);
    vector<Geometry::Row> rows;
    rows.reserve(2*L+1);
    I totlo=0,tothi=0;
    for(int j=-L;j<=L;j++){
        R y={j*Q+t,j*Q+t};
        Geometry::Row z{
          g.hex(ab(sub(y,ch))),g.hex(ab(sub(neg(y),ch))),
          g.square(ab(sub(y,cs))),g.square(ab(sub(neg(y),cs)))};
        rows.push_back(z);
        totlo+=z.p.l+z.m.l-z.q.h-z.n.h;
        tothi+=z.p.h+z.m.h-z.q.l-z.n.l;
    }
    if(totlo>0||tothi<0)return vertical;
    I prelo=0,prehi=0,suflo=totlo,sufhi=tothi;
    for(size_t i=0;i+1<rows.size();i++){
        auto z=rows[i],zz=rows[i+1];
        I dl=z.p.l+z.m.l-z.q.h-z.n.h,dh=z.p.h+z.m.h-z.q.l-z.n.l;
        prelo+=dl;prehi+=dh;suflo-=dl;sufhi-=dh;
        I fl=max(prelo,-sufhi),fh=min(prehi,-suflo);
        if(fl>fh||fl>min(z.p.h,zz.q.h)||fh<-min(zz.m.h,z.n.h))return vertical;
        if(!use_shifts)continue;
        int j=int(i)-L;
        if(fl>0 && !impose(c,ch,cs,t,j,1,fl,b))return disjoint;
        if(fh<0 && !impose(c,ch,cs,t,j,-1,-fh,b))return disjoint;
    }
    return possible;
}
// R8 closed-sample masks, with the same interval for the horizontal
// g-shift imposed on all g-sample points (one shift in centered axes).
static bool point_cover_fails(const Cover& c,R ch,R cs,R g_shift) {
    R v[3]={sub(ch,cs),add(sub(ch,cs),val(1)),sub(neg(ch),cs)};
    vector<Mask> masks[3];
    Mask all=(Mask(1)<<c.n)-1;
    for(int i=0;i<3;i++){
        const R domain=i==1 ? g_shift : R{-c.bound,c.bound};
        vector<R> iv;
        for(Pt p:c.hp)iv.push_back(cap(c.fromH(p,v[i],i==2),domain));
        for(Pt p:c.qp)iv.push_back(cap(c.fromQ(p,v[i],i==2),domain));
        vector<I> ends{domain.l,domain.h};
        for(R x:iv)if(x.l<=x.h){ends.push_back(x.l);ends.push_back(x.h);}
        for(I x:ends){
            Mask m=0;
            for(int j=0;j<c.n;j++)if(iv[j].l<=x&&x<=iv[j].h)m|=Mask(1)<<j;
            vector<Mask> stack{m};
            while(!stack.empty()){
                m=stack.back();stack.pop_back();
                bool split=false;
                for(Mask pair:c.incompatible[i])if((m&pair)==pair){
                    Mask first=pair&(-pair),second=pair^first;
                    stack.push_back(m^first);stack.push_back(m^second);
                    split=true;break;
                }
                if(split)continue;
                auto& a=masks[i];
                if(any_of(a.begin(),a.end(),[&](Mask v){return (m|v)==v;}))continue;
                a.erase(remove_if(a.begin(),a.end(),[&](Mask v){return (m|v)==m;}),a.end());
                a.push_back(m);
            }
        }
    }
    for(Mask a:masks[0])for(Mask b:masks[1]){
        Mask m=a|b;
        for(Mask q:masks[2])if((m|q)==all)return false;
    }
    return true;
}
static void print_counts(const Counts& c) {
    cerr<<"tested="<<c.tested<<" no_centers="<<c.no_centers
        <<" vertical="<<c.vertical<<" shift="<<c.disjoint
        <<" point="<<c.no_point_cover<<" leaves="<<c.leaves;
}
#ifndef WILD11_FLUX_LIBRARY
int main(int argc,char**argv){
    if(argc!=5){cerr<<"usage: flux_shift large2.csv resolution phase_intervals base|shift\n";return 2;}
    int res=atoi(argv[2]), N=atoi(argv[3]);
    string mode=argv[4];
    if(res<1||res>(1<<20)||N<1||N>1024||Q%(2*N)!=0||(mode!="base"&&mode!="shift")) return 2;
    bool use=mode=="shift";
    vector<I> phases{0,Q/2}; // retain base endpoint order (limits)
    for(int i=1;i<N;i++)phases.push_back(i*Q/(2*N));
    ifstream f(argv[1]); if(!f) return 2;
    string line;
    if(!getline(f,line)||line!="family,P,Q,J,Y,k")return 2;
    int geoms=0,candidates=0,skipped=0; Counts total;
    cout<<"family,P,Q,J,Y,k,hex_phase_sign,hex_sign,square_sign,c_lo,c_hi,e_lo,e_hi\n";
    while(getline(f,line)){
        replace(line.begin(),line.end(),',',' ');
        istringstream in(line);int fam,J,Y,k;I P,den;
        if(!(in>>fam>>P>>den>>J>>Y>>k)||fam<0||fam>2||P<=0||den<=0||J<=0||k<=0)return 2;
        if(fam==1){++skipped;continue;} // nonhorizontal hosts, no width jumps
        ++candidates;
        Geometry g(fam,P,den,J,Y,k);Counts c;bool printed=false;
        for(int phase:{-1,1}){
            if(fam!=2&&phase==-1)continue;
            Cover cover(g,phase);
            for(int sh:{-1,1})for(int ss:{-1,1}){
                vector<Box> stack{{{0,g.H.h+Q/2},{-Q,Q}}};
                while(!stack.empty()){
                    Box b=stack.back();stack.pop_back();++c.tested;
                    R ch,cs;
                    if(!g.centers(b.c,b.e,sh,ss,ch,cs)){++c.no_centers;continue;}
                    ShiftBox window{{-cover.bound,cover.bound},{},{}};
                    Result r=possible;
                    for(I t:phases){r=flux(g,cover,ch,cs,t,window,use);if(r!=possible)break;}
                    if(r==vertical){++c.vertical;continue;}
                    if(r==disjoint){
                        ++c.disjoint;
                        // A representative stricter box also passes the baseline
                        // sampled width and closed-point tests at this scale.
                        if(!printed && !cover.fails(ch,cs)
                          && none_of(phases.begin(),phases.end(),[&](I t){return g.fails(ch,cs,t);})){
                            printed=true;
                            cerr<<"STRICT fam="<<fam<<" P/Q="<<P<<"/"<<den<<" k="<<k
                                <<" signs="<<phase<<","<<sh<<","<<ss<<" c="<<b.c.l<<":"<<b.c.h
                                <<" e="<<b.e.l<<":"<<b.e.h<<" a="<<window.a.l<<":"<<window.a.h;
                            for(Cut d:{window.lo,window.hi})
                              cerr<<" cut(t,j,sign,m,b)="<<d.t<<":"<<d.j<<":"<<d.sign<<":"<<d.required<<":"<<d.bound;
                            cerr<<"\n";
                        }
                        continue;
                    }
                    if(point_cover_fails(cover,ch,cs,window.a)){++c.no_point_cover;continue;}
                    I cw=b.c.h-b.c.l,ew=b.e.h-b.e.l;
                    if(max(cw,ew)<=Q/res){
                        cout<<fam<<','<<P<<','<<den<<','<<J<<','<<Y<<','<<k<<','<<phase<<','<<sh<<','<<ss<<','
                            <<b.c.l<<','<<b.c.h<<','<<b.e.l<<','<<b.e.h<<'\n';
                        ++c.leaves;continue;
                    }
                    Box b2=b;R *p=cw>=ew?&b.c:&b.e,*q=cw>=ew?&b2.c:&b2.e;
                    I mid=(p->l+p->h)/2;p->h=mid;q->l=mid;
                    stack.push_back(b);stack.push_back(b2);
                }
            }
        }
        geoms+=(c.leaves>0);total.add(c);
        cerr<<"GEOM fam="<<fam<<" P/Q="<<P<<"/"<<den<<" k="<<k<<" ";print_counts(c);cerr<<"\n";
    }
    cerr<<"TOTAL mode="<<mode<<" resolution="<<res<<" phases="<<phases.size()<<" candidates="<<candidates
        <<" horizontal_skipped="<<skipped<<" geoms="<<geoms<<" ";print_counts(total);cerr<<"\n";
}
#endif
