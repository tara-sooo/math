// Paired half-turn strips. Included in pack.cpp only with -DPAIRED.
int number;
long long hits=0;
K minwidth;
bool small[13];

Tile partner(Tile t,Pt pole) {
    for(int i=0;i<t.n;i++) {
        t.v[i]=pole-t.v[i];
        t.d[i]=mod(t.d[i]+12);
    }
    t.bounds();
    return t;
}

void print_k(K x) {cout<<' '<<x.a<<' '<<x.b<<' '<<x.c<<' '<<x.d;}
void record(int depth,Pt pole,bool full) {
    if(full) hits++; else layers++;
    cout<<(full?"R":"L")<<' '<<number<<' '<<depth;
    print_k(period);
    print_k(pole.x);
    print_k(pole.y);
    for(int i=0;i<depth;i++) {
        auto &t=placed[i][radius];
        cout<<' '<<t.id<<' '<<t.n;
        for(int j=0;j<t.n;j++) {
            print_k(t.v[j].x);
            print_k(t.v[j].y);
        }
    }
    cout<<'\n';
}

void search(int depth,Pt pole,bool free_layer=false) {
    nodes++;
    bool fixed=!(pole.y==Z);
    if(depth==2*total) {
        assert(fixed);
        assert(!free_layer);
        record(depth,pole,true);
        return;
    }
    Pt z;
    int ray,width;
    if(!gap(depth,z,ray,width)) {
        if(fixed) {
            assert(false && "unresolved free layer after fixing pole");
            record(depth,pole,false);
            return;
        }
        K high,twice;
        for(int i=0;i<depth;i++) {
            auto &u=placed[i][radius];
            high=max(high,u.top);
            twice=twice+u.twice_area();
        }
        assert(twice==period*high*2);
        if(depth==total) {
            assert(!free_layer);
            record(depth,pole,false);
            return;
        }
        for(int id=0;id<total;id++) {
            bool seen=false;
            for(int l=0;l<depth;l++) if(placed[l][radius].id==id) seen=true;
            if(seen) continue;
            for(int j=0;j<orig[id].n;j++) for(int sense:{1,-1}) {
                auto t=orient(id,j,sense,0);
                t.move(Z,high);
                if(put(t,depth)) search(depth+1,pole,true);
            }
        }
        return;
    }
    int prev[4]={-1,-1,-1,-1};
    for(int i=0;i<depth;i++) prev[placed[i][radius].id]=i;
    for(int i=0;i<total;i++) {
        int seen=prev[i];
        if(seen>=0 && fixed) continue;
        for(int j=0;j<orig[i].n;j++) if(orig[i].angle[j]<=width)
            for(int sense:{1,-1}) {
                Tile t=orient(i,j,sense,ray);
                t.move(z.x,z.y);
                if(!put(t,depth)) continue;
                if(fixed) {
                    auto u=partner(t,pole);
                    if(put(u,depth+1)) search(depth+2,pole,free_layer);
                } else if(seen<0) {
                    search(depth+1,pole,free_layer);
                } else {
                    auto &old=placed[seen][radius];
                    // The two tile copies are inverse about their common center.
                    // The lowest plus the highest y must be the strip width.
                    if(!((old.bot+t.top)*period==area)) continue;
                    for(int k=0;k<t.n;k++) {
                        Pt center=old.v[0]+t.v[k];
                        if(!(center.y*period==area)) continue;
                        bool ok=true;
                        for(int h=1;h<t.n;h++)
                            if(!(old.v[h]+t.v[(h+k)%t.n]==center)) {ok=false;break;}
                        if(!ok) continue;
                        int n=depth+1;
                        for(int a=0;a<depth;a++) if(a!=seen) {
                            auto u=partner(placed[a][radius],center);
                            if(!put(u,n++)) {ok=false;break;}
                        }
                        if(ok) search(n,center,free_layer);
                    }
                }
            }
    }
}

set<tuple<int,int,K>> starts;
int visits[4];
K height[4];
// Enumerate the rim in order. A positive deficit at any joint must be
// obtainable as a sum of angles, even if unlimited repetitions are allowed.
void rims(int count,int limit,int first,int edge,int start,int last,K p,K high) {
    if(count && start+last<=12 && small[12-start-last] && !(p*5<K{cutoff*48})) {
        bool ok=true;
        for(int i=0;i<total;i++)
            if(visits[i]==2 && !(height[i]*p==area)) ok=false;
        if(ok) starts.emplace(first,edge,p);
    }
    if(count>=limit) return;
    for(int i=first;i<total;i++) if(visits[i]<2) {
        auto &u=orig[i];
        for(int j=0;j<u.n;j++) {
            int a=u.angle[j],b=u.angle[(j+1)%u.n];
            if(count && last+min(a,b)>12) continue;
            auto t=orient(i,j,1,0);
            K q=p+t.v[1].x, h=max(high,t.top);
            if(area<q*h) continue;
            if(visits[i] && !(t.top==height[i])) continue;
            height[i]=t.top;
            visits[i]++;
            if(!count || (last+a<=12 && small[12-last-a]))
                rims(count+1,limit,count?first:i,count?edge:j,count?start:a,b,q,h);
            if(count && a!=b && last+b<=12 && small[12-last-b])
                rims(count+1,limit,first,edge,start,a,q,h);
            visits[i]--;
        }
    }
}

bool paired(int index,int m) {
    auto old=hits;
    number=index;
    starts.clear();
    fill(small,small+13,false);
    small[0]=true;
    minwidth=Z;
    for(int i=0;i<total;i++) {
        auto &u=orig[i];
        K w{500};
        for(int j=0;j<u.n;j++) {
            auto t=orient(i,j,1,0);
            assert(t.bot==Z && t.v[1].y==Z && Z<t.v[1].x);
            w=min(w,t.top);
            for(int h=u.angle[j];h<=12;h++) small[h]|=small[h-u.angle[j]];
        }
        minwidth=max(minwidth,w);
    }
    rims(0,m,0,-1,-1,-1,Z,minwidth);
    for(auto [id,j,p]:starts) {
        period=p;
        seeds++;
        Tile t=orient(id,j,1,0);
        if(put(t,0)) search(1,Pt{});
    }
    return old<hits;
}
