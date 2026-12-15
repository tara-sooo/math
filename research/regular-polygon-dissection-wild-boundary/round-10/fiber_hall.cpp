// Robust horizontal-fiber Hall and ownership propagation. All exclusions use outward integer intervals.
#define ROUND10_LIBRARY
#include "shift_boxes.cpp"
using Set=vector<R>;
Set one(R r){if(r.l<r.h)return {r};return {};}
Set norm(Set a){sort(a.begin(),a.end(),[](R x,R y){return x.l<y.l||(x.l==y.l&&x.h<y.h);});Set b;for(auto r:a)if(r.l<r.h){if(!b.empty()&&r.l<=b.back().h)b.back().h=max(b.back().h,r.h);else b.push_back(r);}return b;}
Set uni(Set a,Set const& b){a.insert(a.end(),b.begin(),b.end());return norm(a);}
Set inter(Set const&a,Set const&b){Set z;for(auto x:a)for(auto y:b){R r=clip(x,y);if(r.l<r.h)z.push_back(r);}return norm(z);}
Set diff(Set a,Set const&b){for(auto y:b){Set z;for(auto x:a){if(x.h<=y.l||y.h<=x.l){z.push_back(x);continue;}if(x.l<y.l)z.push_back({x.l,y.l});if(y.h<x.h)z.push_back({y.h,x.h});}a=move(z);}return a;}
Set outshift(Set const&a,R r){Set z;for(auto x:a)z.push_back(add(x,r));return norm(z);}
Set inshift(Set const&a,R r){Set z;for(auto x:a)if(x.l+r.h<x.h+r.l)z.push_back({x.l+r.h,x.h+r.l});return norm(z);}
bool same(Set const&a,Set const&b){if(a.size()!=b.size())return false;for(size_t i=0;i<a.size();i++)if(a[i].l!=b[i].l||a[i].h!=b[i].h)return false;return true;}
I length(Set const&a){I s=0;for(auto r:a)s+=r.h-r.l;return s;}
struct Slices{Set in,out;};
struct Stats{long long boxes=0,cover=0,hole=0,collision=0,separator=0,surv=0,limited=0;};
// Interval sets are interpreted away from their finitely many endpoints.
// For each actual parameter, remove the endpoint vertical lines and all their group images from the dense generic set.
// A nonempty open interval gap or overlap is then a contradiction on an open phase band.
struct Fiber {
 const Cover& cv;R c,C;R r[3];Stats &stats;
 struct Slot{Slices p,q;R y;array<int,3> dest;array<int,3> prev;array<Set,3>E,Et,Fs,Ft;};
 vector<R> block[3],forced[3];
 Fiber(const Cover& v,R c_,R C_,R const* rr,Stats& st):cv(v),c(c_),C(C_),stats(st){for(int i=0;i<3;i++)r[i]=rr[i];}
 void witness(const char* type,I t,int step,int placement,R y,R span,int i=-1,int j=-1)const{
  auto pr=[](R z){cerr<<'['<<z.l<<','<<z.h<<']';};
  cerr<<"WITNESS "<<type<<" phase="<<t<<" step="<<step<<" placement="<<placement<<" y=";pr(y);cerr<<" x=";pr(span);cerr<<" labels="<<i<<','<<j<<" c=";pr(c);cerr<<" C=";pr(C);for(int h=0;h<3;h++){cerr<<" r"<<h<<'=';pr(r[h]);}cerr<<'\n';
 }
 Slices hex(R y){R z=ab(sub(y,c));if(z.l>cv.H.h)return {};R w=sub(cv.B,divi(z,cv.rt3r));Slices s;s.out=one({-w.h,w.h});if(z.h<=cv.H.l)s.in=one({-w.l,w.l});return s;}
 Slices square(R y){R z=sub(y,C),ky=mul(cv.K,z),uy=mul(cv.U,z);R l=mx(divi(sub(neg(cv.A0),ky),cv.U),divi(add(neg(cv.A0),uy),cv.K));R h=mn(divi(sub(cv.A0,ky),cv.U),divi(add(cv.A0,uy),cv.K));return {one({l.h,h.l}),one({l.l,h.h})};}
 bool test(I t,int steps){
  // Nonexceptional phase band of positive thickness; every point in an open interval is covered generically.
  R phase={t-1,t+1};assert(phase.l>0&&phase.h<Q/2);
  int L=(int)ce(max(ab(c).h+cv.H.h,ab(C).h+cv.g.Wd.h)+3*Q,Q);int N=4*L+2;
  auto idx=[&](int n,int s){assert(n>=-L&&n<=L);return 2*(n+L)+(s==1);};
  vector<Slot> a(N);
  for(int n=-L;n<=L;n++)for(int s:{-1,1}){int i=idx(n,s);auto &z=a[i];z.y=add(point(n*Q),phase);if(s<0)z.y=neg(z.y);z.p=hex(z.y);z.q=square(z.y);z.dest={i,(n+s>=-L&&n+s<=L)?idx(n+s,s):-1,idx(n,-s)};z.prev={i,(n-s>=-L&&n-s<=L)?idx(n-s,s):-1,idx(n,-s)};}
  for(auto &z:a)for(int i=0;i<3;i++)if(z.dest[i]>=0)z.E[i]=inter(z.p.out,outshift(a[z.dest[i]].q.out,neg(r[i])));
  for(int step=0;step<=steps;step++){
   for(auto &z:a)for(int i=0;i<3;i++)z.Et[i].clear();
   for(auto &z:a)for(int i=0;i<3;i++)if(z.dest[i]>=0)a[z.dest[i]].Et[i]=inter(a[z.dest[i]].q.out,outshift(z.E[i],r[i]));
   for(auto &z:a){Set p0=diff(z.p.in,uni(uni(z.E[0],z.E[1]),z.E[2])),q0=diff(z.q.in,uni(uni(z.Et[0],z.Et[1]),z.Et[2]));if(!p0.empty()||!q0.empty()){if(!stats.hole)witness("hole",t,step,p0.empty(),z.y,p0.empty()?q0[0]:p0[0]);stats.hole++;return true;}}
   for(auto &z:a)for(int i=0;i<3;i++){
    int j=(i+1)%3,k=(i+2)%3;z.Fs[i]=uni(z.Fs[i],diff(z.p.in,uni(z.E[j],z.E[k])));z.Ft[i]=uni(z.Ft[i],diff(z.q.in,uni(z.Et[j],z.Et[k])));
   }
   // Forced edge translates exactly by r_i; inshift uses intersection across all possible shifts, safe.
   for(auto &z:a)for(int i=0;i<3;i++)if(z.dest[i]>=0){auto &w=a[z.dest[i]];z.Fs[i]=uni(z.Fs[i],inshift(w.Ft[i],neg(r[i])));w.Ft[i]=uni(w.Ft[i],inshift(z.Fs[i],r[i]));}
   for(auto &z:a)for(int i=0;i<3;i++)for(int j=i+1;j<3;j++){Set s0=inter(z.Fs[i],z.Fs[j]),t0=inter(z.Ft[i],z.Ft[j]);if(!s0.empty()||!t0.empty()){if(!stats.collision)witness("collision",t,step,s0.empty(),z.y,s0.empty()?t0[0]:s0[0],i,j);stats.collision++;return true;}}
   bool changed=false;
   for(auto &z:a)for(int i=0;i<3;i++)if(z.dest[i]>=0){int j=(i+1)%3,k=(i+2)%3;auto &w=a[z.dest[i]];Set f=uni(uni(z.Fs[j],z.Fs[k]),inshift(uni(w.Ft[j],w.Ft[k]),neg(r[i])));Set e=diff(z.E[i],f);if(!same(e,z.E[i])){changed=true;z.E[i]=move(e);}}
   if(!changed||step==steps)break;
  }
  // Any forced interval of positive length provides an open band of core interior.
  // An empty allowed slice in a band prevents that core interior crossing the band.
  for(auto &z:a)for(int i=0;i<3;i++){
   if(!z.Fs[i].empty())forced[i].push_back(z.y);
   if(z.E[i].empty()&&!z.p.in.empty())block[i].push_back(z.y);
  }
  for(int i=0;i<3;i++)if(!forced[i].empty()){
   I lo=INT64_MAX,hi=INT64_MIN;for(auto y:forced[i]){lo=min(lo,y.h);hi=max(hi,y.l);}
   for(auto y:block[i])if(lo<y.l&&hi>y.h){if(!stats.separator){witness("separator",t,steps,0,y,{0,0},i);cerr<<"FORCED-HEIGHTS below_upper="<<lo<<" above_lower="<<hi<<'\n';}stats.separator++;return true;}
  }
  return false;
 }
};
// Fixed-center-box sample interval cache. It includes true full-slice constraints and topological cuts.
struct Cache{
 const Cover& cv;R c,C;R dom[3];vector<R> Ivs[3];vector<pair<Mask,Mask>> split[3];Mask must[3]={};
 Cache(const Cover& v,R c_,R C_):cv(v),c(c_),C(C_){
  for(int i=0;i<3;i++)dom[i]={-cv.bound,cv.bound};cv.cuts(c,C,split,dom);cv.symcuts(c,C,split,dom);
  R vs[3]={sub(c,C),add(sub(c,C),point(Q)),sub(neg(c),C)};
  for(int i=0;i<3;i++){for(Pt p:cv.hp)Ivs[i].push_back(cv.fromH(p,vs[i],i));for(Pt p:cv.qp)Ivs[i].push_back(cv.fromQ(p,vs[i]));
   if(i==0&&c.l>=0)for(int j:{4,5,6,7,8})must[i]|=Mask(1)<<j;
   if(i==1&&c.h<=-Q/2)for(int j:{16,17,18,19,20})must[i]|=Mask(1)<<j;
   for(int j=0;j<cv.n;j++)if((must[i]>>j)&1)dom[i]=clip(dom[i],Ivs[i][j]);
  }
 }
 bool prune(R (&r)[3])const{
  Mask poss[3]={},own[3]={must[0],must[1],must[2]};Mask all=(Mask(1)<<cv.n)-1;
  for(int i=0;i<3;i++){r[i]=clip(r[i],dom[i]);if(r[i].l>r[i].h)return true;for(int j=0;j<cv.n;j++){R u=clip(r[i],Ivs[i][j]);if(u.l<=u.h)poss[i]|=Mask(1)<<j;}}
  for(int pass=0;pass<16;pass++){
   Mask before[3]={poss[0],poss[1],poss[2]};R old[3]={r[0],r[1],r[2]};
   if((poss[0]|poss[1]|poss[2])!=all)return true;
   for(int i=0;i<3;i++){
    own[i]|=poss[i]&~(poss[(i+1)%3]|poss[(i+2)%3]);if((own[i]&poss[i])!=own[i])return true;
    for(Mask p:cv.inc[i])if(own[i]&p){if((own[i]&p)==p)return true;poss[i]&=~(p&~own[i]);}
    for(auto [a,b]:split[i]){if((own[i]&a)&&(own[i]&b))return true;if(own[i]&a)poss[i]&=~b;if(own[i]&b)poss[i]&=~a;}
    for(int j=0;j<cv.n;j++)if((own[i]>>j)&1){r[i]=clip(r[i],Ivs[i][j]);if(r[i].l>r[i].h)return true;}
    for(int j=0;j<cv.n;j++)if((poss[i]>>j)&1){R u=clip(r[i],Ivs[i][j]);if(u.l>u.h)poss[i]&=~(Mask(1)<<j);}
   }
   if(cv.topo(poss[0],poss[1],poss[2],c))return true;
   bool same=true;for(int i=0;i<3;i++)if(poss[i]!=before[i]||old[i].l!=r[i].l||old[i].h!=r[i].h)same=false;if(same)break;
  }
  return false;
 }
};
struct Shiftbox{R r[3];};
int main(int argc,char**argv){
 assert(argc>=5);ifstream f(argv[1]);int mm=atoi(argv[2]),kk=atoi(argv[3]),res=atoi(argv[4]);long long budget=argc>5?atoll(argv[5]):1000000;int phases=argc>6?atoi(argv[6]):8,steps=argc>7?atoi(argv[7]):8;string l;getline(f,l);Stats st;long long input=0;Geom g(mm,kk);Cover cover(g);cout<<"m,k,sh,ss,c_lo,c_hi,e_lo,e_hi,r0_lo,r0_hi,r1_lo,r1_hi,r2_lo,r2_hi\n";
 while(getline(f,l)){replace(l.begin(),l.end(),',',' ');istringstream is(l);int m,k,sh,ss;Box b;Shiftbox init;is>>m>>k>>sh>>ss>>b.c.l>>b.c.h>>b.e.l>>b.e.h;for(auto &r:init.r)is>>r.l>>r.h;if(m!=mm||k!=kk)continue;input++;
  R q=clip(add(add(b.c,sub(point(g.H),g.Wd)),b.e),{0,g.H+g.Wd.h});if(q.l>q.h||b.c.l+q.l>g.H+g.Wd.h)continue;R c=sh==1?b.c:neg(b.c),C=ss==1?q:neg(q);
  Cache cache(cover,c,C);vector<Shiftbox> todo{init};auto emit=[&](Shiftbox const& x){cout<<m<<','<<k<<','<<sh<<','<<ss<<','<<b.c.l<<','<<b.c.h<<','<<b.e.l<<','<<b.e.h;for(auto r:x.r)cout<<','<<r.l<<','<<r.h;cout<<'\n';};
  while(!todo.empty()){auto x=todo.back();todo.pop_back();if(st.boxes>=budget){emit(x);st.limited++;continue;}st.boxes++;
   if(cache.prune(x.r)){st.cover++;continue;}
   Fiber fiber(cover,c,C,x.r,st);bool bad=false;
   // All selected bands are exact rational bands. Midpoint order first improves early exclusion.
   for(int j=0;j<phases;j++){int z=(j%2==0)?(phases/2+j/2):(phases/2-1-j/2);I t=(2*z+1)*Q/(4*phases);if(fiber.test(t,steps)){bad=true;break;}}if(bad)continue;
   int i=0;for(int j=1;j<3;j++)if(x.r[j].h-x.r[j].l>x.r[i].h-x.r[i].l)i=j;
   if(x.r[i].h-x.r[i].l<=Q/res){emit(x);st.surv++;continue;}
   I mid=(x.r[i].l+x.r[i].h)/2;auto y=x;x.r[i].h=mid;y.r[i].l=mid;todo.push_back(x);todo.push_back(y);
  }
  if(input%100==0||input<10)cerr<<"input="<<input<<" boxes="<<st.boxes<<" cover="<<st.cover<<" holes="<<st.hole<<" coll="<<st.collision<<" sep="<<st.separator<<" survivors="<<st.surv<<" limited="<<st.limited<<'\n';
 }
 cerr<<"TOTAL m="<<mm<<" k="<<kk<<" input="<<input<<" boxes="<<st.boxes<<" cover="<<st.cover<<" holes="<<st.hole<<" collisions="<<st.collision<<" separators="<<st.separator<<" survivors="<<st.surv<<" limited="<<st.limited<<'\n';
}
