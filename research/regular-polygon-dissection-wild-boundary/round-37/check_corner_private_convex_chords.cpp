// One true square-corner tip, normalized by dihedral symmetry. Compile this file.
// The complete Round 37 closed-apex verifier is reused unchanged.
#define main standard_square_verifier_main
#include "check_square_closed_apices.cpp"
#undef main

// A candidate *closed frontier* edge. A foreign incidence at a true square
// corner must continue on its opposite site even if that site is on the
// triangle rim (the true angle there is at least pi, never another tip).
bool seam_edge(int tag,int i,V z,I dz,int depth,bool require_next,const Motion m[]){
 const Motion&a=m[i]; V w=tag?a.g(z):a.f(z); I ew=dz+a.e+pad;
 I margin=tag?sm(w):hm(w); if(margin < -ew)return false;
 if(!depth||(!require_next&&margin<=ew))return true;
 for(int j=0;j<3;j++)if(j!=i&&seam_edge(1-tag,j,w,ew,depth-1,false,m))return true;
 return false;
}
// If a positive conditional step is used, the site and its relevant image
// are true host points. Upper/lower bounds use a nominal interior inverse
// or forward evaluation, or assume a true legal image in a miss test.
struct Wt{int lo,hi;};
Wt weight(int tag,int i,V z,I dz,int depth,const Motion m[]){
 auto&a=m[i]; V w=tag?a.g(z):a.f(z); I dw=dz+a.e+pad;
 I mar=tag?sm(w):hm(w); if(mar < -dw)return {0,0};
 if(!depth)return {0,12};
 bool inside=mar>dw;
 int l=inside?12:0,u=12;
 for(int j=0;j<3;j++)if(j!=i){auto q=weight(1-tag,j,w,dw,depth-1,m); l-=q.hi;u-=q.lo;}
 if(!inside)l=0;
 return {max(0,l),max(0,u)};
}
I gateLeaves=0;
bool gateFail(int mode,const Box &B,const Motion m[],I W){
 int ds=W>D/9?1:W>D/16?2:W>D/25?3:W>D/38?4:5;
 int a=-1,c=-1;
 auto has=[](int i,int t){return ((t+4-fr[i])%4)<nz[i];};
 for(int i=1;i<3;i++){if(has(i,0))a=i;if(has(i,2))c=i;}
 if(a<0||c<0||a==c)abort();
 int bits[4]={0,0,0,0};
 for(int t=0;t<4;t++)for(int i=0;i<3;i++) {
    if((i==0 && t!=1)||(i>0&&!has(i,t)))continue;
    if(!seam_edge(1,i,Z4[t],0,ds,true,m))continue;
    bits[t]|=1<<i;
 }
 for(int t=0;t<4;t++)if(!bits[t])return true;
 if(W<D/6){
   for(int t=0;t<4;t++){
     int l=0,u=0;
     for(int i=0;i<3;i++){
       if(i==0&&t==0){l+=2;u+=2;continue;}
       if(!(bits[t]&(1<<i)))continue;
       auto q=weight(1,i,Z4[t],0,min(ds,4),m);
       if(q.lo>q.hi)return true;
       l+=q.lo;u+=q.hi;
     }
     if(l>3||u<3)return true;
   }
 }
 // Protected complete true sides. The C-owner alone occupies C and the
 // A-foreign owner occupies the AD-germ, whereas label 0 occupies the
 // AB-germ. If 0 actually owns B it holds the whole AB: both other labels
 // meet an off-AB rim point absent from 0 (the AD germ and true C).
 // If the C-owner owns D it holds CD: the other two own A, absent from it.
 // If the A-foreign owner owns D it holds AD: 0 meets the AB germ missing
 // from it, the C-owner meets C missing from it.
 auto seg=[&](int i,int k){
   V end=Z4[(k+1)%4],start=Z4[k];
   int div=W>D/12?4:W>D/26?8:16;
   for(int t=1;t<div;t++){
     V q=start+(end-start)*(t*D/div);
     if(!seam_edge(1,i,q,4,ds,false,m))return false;
     if(W<D/10){
       V p=m[i].g(q);
       if(forced(0,p,m[i].e+pad+4,i,m,ds>=3?2:1))return false;
     }
   }
   return true;
 };
 // If these segments cannot exist, rule out the corresponding owner of
 // their far endpoint; the resulting sets must still cover all corners.
 if((bits[1]&1)&&!seg(0,0))bits[1]&=~1;
 if((bits[3]&(1<<c))&&!seg(c,2))bits[3]&=~(1<<c);
 if((bits[3]&(1<<a))&&!seg(a,3))bits[3]&=~(1<<a);
 if(!bits[1]||!bits[3])return true;
 // Every triangle side is covered by its two endpoint labels. The two
 // complete image segments from its ends admit a single switch jointly.
 if(W<D/5){
   const int div=W>D/16?8:W>D/28?16:32;
   for(int i=0;i<3;i++){
    int j=(i+1)%3; bool lostI=false;
    for(int t=1;t<div;t++) {
     V q=m[i].v+(m[j].v-m[i].v)*(t*D/div);
     if(!lostI&&!seam_edge(0,i,q,50,ds,false,m))lostI=true;
     if(lostI&&!seam_edge(0,j,q,50,ds,false,m))return true;
    }
   }
 }
 return false;
}

constexpr int MESH=65536;
struct Iv{int l,r;};
bool linecut(I a,I b,I cap,Iv &J){
 if(a<=cap&&b<=cap)return true;
 if(a>cap&&b>cap)return false;
 if(a<=cap){int u=int((__int128)(cap-a)*MESH/(b-a))+2;J.r=min(J.r,u);}
 else {int u=int((__int128)(a-cap)*MESH/(a-b))-2;J.l=max(J.l,u);}
 return J.l<=J.r;
}
// Strictly transverse rim hits at a nonterminal prefix occur only for
// finitely many root parameters per fixed pose and finite word tree.
// Retain a possible tangent return without imposing any next label.
void intervalWords(int tag,int i,V x,V y,I err,I ang,I orig,Iv J,int left,const Motion m[],vector<Iv>& out){
 if(J.l>J.r)return;
 const Motion &mot=m[i];V u=tag?mot.g(x):mot.f(x),v=tag?mot.g(y):mot.f(y);
 I dp=err+mot.e+pad,ag=ang+mot.delta+80;int nf=tag?3:4;I c=tag?R/2:H;
 I va[4],vb[4];for(int j=0;j<nf;j++){
   V n=tag?E[j]*(-D):N[j];va[j]=n.dot(u);vb[j]=n.dot(v);
   if(!linecut(va[j],vb[j],c+dp,J))return;
 }
 if(left==1){out.push_back(J);return;}
 for(int j=0;j<nf;j++)if(abs(vb[j]-va[j])<=orig*ag/D+800){
   Iv B=J;if(linecut(-va[j],-vb[j],-c+dp,B))out.push_back(B);
 }
 for(int k=0;k<3;k++)if(k!=i)intervalWords(1-tag,k,u,v,dp,ag,orig,J,left-1,m,out);
}
vector<Iv> continuum(int tag,int i,V x,V y,I e,int depth,const Motion m[]){
 vector<Iv> a,b;I len=rad(y-x)+180;
 intervalWords(tag,i,x,y,e+180,0,len,{0,MESH},depth,m,a);
 sort(a.begin(),a.end(),[](const Iv&u,const Iv&v){return u.l<v.l||(u.l==v.l&&u.r<v.r);});
 for(auto v:a){if(b.empty()||v.l>b.back().r+1)b.push_back(v);else b.back().r=max(b.back().r,v.r);}return b;
}
int initial(const vector<Iv>& b){return (!b.empty()&&b.front().l<=0)?b.front().r:0;}
int terminal(const vector<Iv>& b){return (!b.empty()&&b.back().r>=MESH)?b.back().l:MESH;}
bool complete(const vector<Iv>& b){return initial(b)>=MESH;}
int terminalPure[3][3];
bool packetFail(int mode,const Motion m[],I W){
 auto has=[](int i,int k){return (k+4-fr[i])%4<nz[i];};int donor=has(1,0)?1:2,c=3-donor;
 int dep=W>D/10?2:W>D/18?3:W>D/27?4:W>D/45?5:6;
 for(int i=0;i<3;i++){int j=(i+1)%3;auto f=continuum(0,i,m[i].v,m[j].v,30,dep,m);
   auto b=continuum(0,j,m[i].v,m[j].v,30,dep,m);
   int ai=initial(f),bj=terminal(b);if(ai+2<bj)return true;
   terminalPure[i][j]=max(0,bj-5);terminalPure[j][i]=max(0,MESH-ai-5);
 }
 for(int q=0;q<2;q++){
   int i=q?donor:0,k=q?3:1;
   int L=initial(continuum(1,i,Z4[0],Z4[k],5,dep,m));
   if(L==MESH)L+=initial(continuum(1,i,Z4[k],Z4[2],5,dep,m));
   int R0=MESH+terminal(continuum(1,c,Z4[k],Z4[2],5,dep,m));
   if(R0==MESH)R0=terminal(continuum(1,c,Z4[0],Z4[k],5,dep,m));
   if(L+2<R0)return true;
 }
 if(!has(c,1)){
   int j=m[0].s==1?1:2; V q=m[0].g(Z4[1]);
   if(!complete(continuum(1,0,Z4[0],Z4[1],5,dep,m)))return true;
   // The starting source point's displacement is at most mot[0].e+pad;
   // a variation of it also affects the wing direction, so the angular
   // test is disabled on this subsegment by leaving the original length
   // test to exact fixed primary segments only.
   vector<Iv> z;intervalWords(0,j,q,m[j].v,m[0].e+pad+230,D,rad(m[j].v-q)+3000,{0,MESH},dep,m,z);
   sort(z.begin(),z.end(),[](auto a,auto b){return a.l<b.l;});
   int u=0;for(auto a:z){if(a.l>u+1)break;u=max(u,a.r);}if(u<MESH)return true;
 }
 return false;
}


struct RBar {int i,facet;V u,v; bool accU,accV;};
static V mixPoint(V a,V b,int k){return a+(b-a)*(I(k)*D/MESH);}
bool inverseCross(const Motion m[],I W){
 auto has=[](int i,int k){return (k+4-fr[i])%4<nz[i];};
 int donor=has(1,0)?1:2,c=3-donor;
 int depth=W>D/10?2:W>D/19?3:W>D/30?4:W>D/55?5:6;
 auto knownAcc=[&](int i,int k){
   if(k==0)return i==0||i==donor;
   if(k==2)return i==c;
   int bs=(k==1)?1:0;
   for(int j=1;j<3;j++)if(has(j,k))bs|=1<<j;
   return bs==(1<<i);
 };
 vector<RBar> bars;
 auto walk=[&](int i,int u,int v,int w,int amount){
  auto single=[&](int a,int b,int len){
    if(len<=5)return;
    int facet=(a+1)%4==b?a:b;
    bool complete=(len>=MESH);V z=complete?Z4[b]:mixPoint(Z4[a],Z4[b],len-3);
    bars.push_back({i,facet,Z4[a],z,knownAcc(i,a),complete&&knownAcc(i,b)});
  };
  single(u,v,min(MESH,amount));if(amount>MESH)single(v,w,amount-MESH);
 };
 for(int q=0;q<2;q++){
   int i=q?donor:0,k=q?3:1;
   int L=initial(continuum(1,i,Z4[0],Z4[k],5,depth,m));
   if(L==MESH)L+=initial(continuum(1,i,Z4[k],Z4[2],5,depth,m));
   int R0=MESH+terminal(continuum(1,c,Z4[k],Z4[2],5,depth,m));
   if(R0==MESH)R0=terminal(continuum(1,c,Z4[0],Z4[k],5,depth,m));
   if(L+2<R0)return true;
   // At one exact switch i -> c; outer endpoint ranges give forced closed prefixes
   // and suffixes. R0 <= actual switch <= L in MESH units along 0,k,2.
   walk(i,0,k,2,R0);walk(c,2,k,0,2*MESH-L);
 }
 auto miss=[&](int tag,int j,V p,I e){
     if(!seam_edge(tag,j,p,e,depth,false,m))return true;
     return W<D/16&&forced(tag,p,e,j,m, W<D/30?2:1);
 };
 for(auto a:bars)for(auto b:bars)if(a.i<b.i){
   const Motion &f=m[a.i],&g=m[b.i];
   V au=f.g(a.u),av=f.g(a.v),bu=g.g(b.u),bv=g.g(b.v);
   I T=f.e+g.e+4*max(f.delta,g.delta)+7*pad;
   I a0=H-N[b.facet].dot(g.f(au)),a1=H-N[b.facet].dot(g.f(av));
   I b0=H-N[a.facet].dot(f.f(bu)),b1=H-N[a.facet].dot(f.f(bv));
   if(!((a0>T&&a1< -T)||(a1>T&&a0< -T)))continue;
   if(!((b0>T&&b1< -T)||(b1>T&&b0< -T)))continue;
   if((a0>0?a.accU:a.accV)||(b0>0?b.accU:b.accV))return true;
   if(miss(0,b.i,a0>0?au:av,f.e+2*pad)||miss(0,a.i,b0>0?bu:bv,g.e+2*pad))return true;
 }
 return false;
}
bool triangleStarCell(int tag,V z,I h,int level,int depth,const Motion m[],bool mass){
 I dz=(143*h)/100+300;
 if((tag?hm(z):sm(z))< -dz)return false;
 for(int i=0;i<3;i++)if(!seam_edge(tag,i,z,dz,depth,false,m))return false;
 if(level<=1&&mass&&(forced(tag,z,dz,0,m,2)||forced(tag,z,dz,1,m,2)))return false;
 if(level<=0)return true;
 I p=(h+1)/2;
 for(int u:{-1,1})for(int v:{-1,1})
   if(triangleStarCell(tag,{z.x+u*p,z.y+v*p},p,level-1,depth,m,mass))return true;
 return false;
}
bool genuineTriplesMissing(const Motion m[],I W){
 int depth=W>D/13?2:W>D/26?3:W>D/45?4:5;
 int level=W>D/20?4:W>D/42?5:6;
 return !triangleStarCell(0,{0,0},R+200,level,depth,m,W<D/24)
    || !triangleStarCell(1,{0,0},D+200,level,depth,m,W<D/24);
}


struct Wing {int tag,id,step; V a,b;I err;};
struct SegRange{int l=0,r=4096;};
bool acceptHalf(I p,I q,I margin,SegRange &k){
 // Inscribe an interval where the affine interpolation is strictly > margin.
 // One extra mesh unit covers division and integer interpolation.
 if(p>margin&&q>margin)return k.l<k.r;
 if(p<=margin&&q<=margin)return false;
 if(p<=margin){int l=int((__int128)(margin-p)*4096/(q-p))+2;k.l=max(k.l,l);}
 else{int r=int((__int128)(p-margin)*4096/(p-q))-2;k.r=min(k.r,r);}
 return k.l<k.r;
}
V win(V a,V b,int k){return a+(b-a)*(I(k)*D/4096);}
I slackN(int tag,int fac,V p){return tag?H-N[fac].dot(p):R/2+E[fac].dot(p);}
int nfaces(int tag){return tag?4:3;}
bool allInside(int tag,V a,V b,I m,SegRange& k){
 for(int f=0;f<nfaces(tag);f++)if(!acceptHalf(slackN(tag,f,a),slackN(tag,f,b),m,k))return false;
 return true;
}
vector<SegRange> forbidden(int tag,int i,V a,V b,I err,SegRange k,const Motion mm[]){
 const Motion&m=mm[i];
 V u=tag?m.g(a):m.f(a),v=tag?m.g(b):m.f(b);
 vector<SegRange> ans;
 for(int f=0;f<nfaces(1-tag);f++){
    SegRange l=k;
    if(acceptHalf(-slackN(1-tag,f,u),-slackN(1-tag,f,v),err+m.e+2*pad+100,l))ans.push_back(l);
 }
 sort(ans.begin(),ans.end(),[](auto a,auto b){return a.l<b.l;});
 vector<SegRange> v0;
 for(auto t:ans){if(v0.empty()||v0.back().r<t.l)v0.push_back(t);else v0.back().r=max(v0.back().r,t.r);}
 return v0;
}
int wsign(Wing p,V q,I eq){
 V a=p.b-p.a,b=q-p.a;
 __int128 v=(__int128)a.x*b.y-(__int128)a.y*b.x;
 I e=p.err+30, d=eq+30;
 __int128 t=(__int128)(2*e)*b.norm()+(__int128)(d+e)*a.norm()+(__int128)2*e*(d+e);
 return v>t?1:(v< -t?-1:0);
}
bool proper(Wing a,Wing b){
 if(a.tag!=b.tag)return false;
 return wsign(a,b.a,b.err)*wsign(a,b.b,b.err)==-1
      && wsign(b,a.a,a.err)*wsign(b,a.b,a.err)==-1;
}
bool pureFrontiers(Box&B,const Motion m[],I W){
 vector<Wing> seen;seen.reserve(180);
 auto place=[&](int tag,int i,V a,V b,I err,int step){
  auto&m0=m[i];
  Wing w={1-tag,i,step,tag?m0.g(a):m0.f(a),tag?m0.g(b):m0.f(b),err+m0.e+2*pad+150};
  if((w.b-w.a).norm()<=2*w.err)return false; // discarding a constraint only
  for(auto u:seen)if(proper(u,w))return true;
  if(seen.size()<160)seen.push_back(w);
  return false;
 };
 // The geometric endpoint owner j cannot reach this prefix, and the third
 // *physical* material misses the true opposite side (Round 37 zero-remote).
 Bounds f[3];for(int i=0;i<3;i++)f[i].init(B.p+3*i,i);
 for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j){
  bool fst=(j+1)%3==i;const auto&g=f[j];
  const auto&z=(fst==(m[j].s>0))?g.r:g.l;
  I len=max(max(I(0),L-min(diam,z.maxat(B.p+3*j,g.c))-150), L*terminalPure[i][j]/MESH-180);
  V dif=E[j]-E[i],u={dif.x*D/(2*A),dif.y*D/(2*A)};
  if(len>0&&place(0,i,m[i].v,m[i].v+u*len,110,0))return true;
 }
 // The source ray of the fixed mover along exact AB ends at B, not at the
 // square diameter. On the true remainder the other endpoint material is pure.
 int j0=(m[0].s==1)?1:2;
 if(place(0,j0,m[0].g(Z4[1]),m[j0].v,m[0].e+2*pad+80,0))return true;
 // Pure square-side banks: throughout the interval both rival masks miss.
 for(int f0=0;f0<4;f0++){
  V a=Z4[f0],b=Z4[(f0+1)%4];vector<SegRange> bad[3];
  for(int i=0;i<3;i++)bad[i]=forbidden(1,i,a,b,80,{0,4096},m);
  for(int i=0;i<3;i++)for(auto p:bad[(i+1)%3])for(auto q:bad[(i+2)%3]){
     int l=max(p.l,q.l),r=min(p.r,q.r);
     if(l<r&&place(1,i,win(a,b,l),win(a,b,r),100,0))return true;
  }
 }
 int depth=W>D/14?2:W>D/26?3:W>D/55?4:5;
 // At an interior pure bank for i with the third closed mask absent, the
 // other bank is an actual open half-disk of the remaining label, hence
 // that very label carries another straight one-bank germ in the other tag.
 for(size_t h=0;h<seen.size();h++){
    Wing w=seen[h];if(w.step>=depth)continue;
    SegRange inner;if(!allInside(w.tag,w.a,w.b,w.err+2*pad+80,inner))continue;
    for(int k=0;k<3;k++)if(k!=w.id){
        int j=3-w.id-k;
        for(auto z:forbidden(w.tag,k,w.a,w.b,w.err,inner,m)){
           V a=win(w.a,w.b,z.l),b=win(w.a,w.b,z.r);
           if(place(w.tag,j,a,b,w.err+100,w.step+1))return true;
        }
    }
 }
 // Any counterfactual triangle-rim label runs on a complete interval
 // from its own true vertex. An interior transverse intersection with an
 // already proved pure frontier in the target bounds that endpoint. The
 // other triangle endpoint label is pure on the strict remainder.
 int ub[3][3]={};for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j)
   ub[i][j]=MESH-terminalPure[j][i];
 size_t swSeen=seen.size();int divisions=W>D/22?10:16;
 for(int it=0;it<2;it++){
  int take=0;
  for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j){
    for(int u=1;u<=divisions;u++){
      int t=u*MESH/divisions;
      if(t>=ub[i][j])break;
      V z=m[i].v+(m[j].v-m[i].v)*(I(t)*D/MESH);
      Wing w={1,i,0,m[i].f(m[i].v),m[i].f(z),m[i].e+2*pad+150};
      bool pierce=false;for(auto p:seen)if(proper(w,p)){pierce=true;break;}
      if(!pierce)continue;
      ub[i][j]=t+4;
      if(ub[i][j]+ub[j][i]<MESH-8)return true;
      if(MESH-t-14>terminalPure[j][i]){
        int k=t+14;if(k<MESH){V a=m[i].v+(m[j].v-m[i].v)*(I(k)*D/MESH);
          if(place(0,j,a,m[j].v,150,0))return true;++take;}
      }
      break;
    }
  }
  if(!take||seen.size()<=swSeen)break;swSeen=seen.size();
 }
 return false;
}


bool redundantSquareMask(const Motion m[]){
 // Each label is geometrically exclusive somewhere on the true square rim
 // (square_needs_all_three_finite_triangle_masks.md; actual cores required).
 // Show positive or closed solid coverage of all four facets by the two
 // other triangles, separately in every possible physical B,D assignment.
 auto has=[](int i,int k){return(k+4-fr[i])%4<nz[i];};int a=has(1,0)?1:2,c=3-a;
 int options[4]={1|(1<<a),1,1<<c,0};
 for(int j=1;j<3;j++)for(int t:{1,3})if(has(j,t))options[t]|=1<<j;
 SegRange in[3][4];
 for(int i=0;i<3;i++)for(int f=0;f<4;f++){
   V q=m[i].g(Z4[f]),r=m[i].g(Z4[(f+1)%4]); SegRange k;
   if(!allInside(0,q,r,m[i].e+2*pad+100,k))k={4097,-1};
   in[i][f]=k;
 }
 // A is genuinely in 0 and a; C genuinely in c. In addition the finite
 // triangle of the fixed motion geometrically contains closed AB in every
 // valid pose. At B,D choose at least one true owner from its candidate set.
 for(int b=0;b<3;b++)if(options[1]&(1<<b))for(int d=0;d<3;d++)if(options[3]&(1<<d)){
   int avail[4]={options[0],1|(1<<b),options[2],1<<d};
   bool dead=false;
   for(int omit=0;omit<3&&!dead;omit++){
     bool full=true;
     for(int f=0;f<4&&full;f++){
       SegRange t[2];int idx=0;
       for(int i=0;i<3;i++)if(i!=omit){SegRange p=in[i][f];
         bool L=avail[f]&(1<<i),R=avail[(f+1)%4]&(1<<i);
         if(i==0&&f==0){L=R=true;}
         if(L&&R)p={0,4096};
         else if(p.l<=p.r){if(L)p.l=0;if(R)p.r=4096;}
         else if(L)p={0,0};else if(R)p={4096,4096};
         t[idx++]=p;
       }
       if(t[0].l>t[1].l)swap(t[0],t[1]);
       full=t[0].l==0&&(t[0].r==4096||(t[1].l<=t[0].r&&t[1].r==4096));
     }
     if(full)dead=true;
   }
   if(!dead)return false;
 }
 return true;
}


struct FP {double x,y;};
struct HP {double x,y,c;};
using Poly=vector<FP>;
struct Kernel {HP row[4];int n;};
Poly clip(const Poly& A,HP z,double margin,int sig){
 Poly B;if(A.empty())return B;FP a=A.back();double va=sig*(z.c+z.x*a.x+z.y*a.y)-margin;
 for(auto b:A){double vb=sig*(z.c+z.x*b.x+z.y*b.y)-margin;
   if((va>0)!=(vb>0)){double t=va/(va-vb);B.push_back({a.x+t*(b.x-a.x),a.y+t*(b.y-a.y)});}
   if(vb>0)B.push_back(b);a=b;va=vb;
 }return B;
}
template<class G> Kernel tableH(int tag,G g){
 V u=g(V{0,0}),v=g(V{D,0}),w=g(V{0,D});
 Kernel z;z.n=nfaces(tag);for(int f=0;f<z.n;f++){
  I base=slackN(tag,f,u);z.row[f]={double(slackN(tag,f,v)-base)/D,double(slackN(tag,f,w)-base)/D,double(base)};
 }return z;
}
Poly ins(Poly A,const Kernel& z,double m){for(int i=0;i<z.n&&A.size()>=3;i++)A=clip(A,z.row[i],m,1);return A;}
bool starProbe(int tag,V p,const Motion m[],Stats&st){
 if((tag?hm(p):sm(p))<=2*pad)return false;
 if(kill(tag,p,m,st))return true;
 if(blocked(tag,p,m,1)){st.two++;return true;}return false;
}
struct DynStar{
 int tag,nodes=0;const Motion* m;Stats*st;
 Kernel w[3],x[3][3],v[3][3][3];
 vector<V>*hit;
 bool rec(int i,const Poly&P){
   if(P.size()<3||++nodes>650)return false;
   if(i==3){
     double x0=0,y0=0;for(auto a:P){x0+=a.x;y0+=a.y;}
     V a={I(x0/P.size()),I(y0/P.size())};if(!starProbe(tag,a,m,*st))return false;
     (*hit)[tag]=a;return true;
   }
   double e=m[i].e+pad+600;
   for(int f=0;f<w[i].n;f++){auto Q=clip(P,w[i].row[f],e,-1);if(rec(i+1,Q))return true;}
   for(int j=0;j<3;j++)if(j!=i){
     double d=e+m[j].e+pad+120;
     auto Q=ins(P,x[i][j],d);if(Q.size()<3)continue;
     int k=(j+1)%3,l=(j+2)%3;double dk=d+m[k].e+pad+150,dl=d+m[l].e+pad+150;
     for(int a=0;a<v[i][j][k].n;a++){
       auto R=clip(Q,v[i][j][k].row[a],dk,-1);if(R.size()<3)continue;
       for(int b=0;b<v[i][j][l].n;b++){auto S=clip(R,v[i][j][l].row[b],dl,-1);if(rec(i+1,S))return true;}
     }
   }
   return false;
 }
 bool run(){
   auto step=[&](int h,int i,V a){return h?m[i].g(a):m[i].f(a);};
   for(int i=0;i<3;i++){
     auto z=[&](V a){return step(tag,i,a);};w[i]=tableH(1-tag,z);
     for(int j=0;j<3;j++)if(j!=i){
        auto zz=[&](V a){return step(1-tag,j,z(a));};x[i][j]=tableH(tag,zz);
        for(int k=0;k<3;k++)if(k!=j)v[i][j][k]=tableH(1-tag,[&](V a){return step(tag,k,zz(a));});
     }
   }
   Poly host;
   if(tag)for(V a:Z4)host.push_back({double(a.x),double(a.y)});
   else for(V a:E){V b=a*R;host.push_back({double(b.x),double(b.y)});}
   return rec(0,host);
 }
};
bool anyStarProof(const Motion m[],Stats&st,I W,int d){
 // Polygon clipping only *proposes* probes. A proposal can reject only
 // after the integer host tests and original exact kill()/blocked() have
 // verified an actual strict geometric/area contradiction for this box.
 static V cache[2][28];static int n[2],seq[2];static vector<V> hit(2);
 if(W>D/5)return false;
 for(int tag=0;tag<2;tag++)for(int j=0;j<n[tag];j++)if(starProbe(tag,cache[tag][j],m,st))return true;
 if(d%3!=0&&W>D/32)return false;
 for(int tag=0;tag<2;tag++){
     DynStar v;v.tag=tag;v.m=m;v.st=&st;v.hit=&hit;
     if(v.run()){
       cache[tag][seq[tag]++%28]=hit[tag];n[tag]=min(28,n[tag]+1);
       return true;
     }
 }return false;
}


struct RootBar {Wing w;bool ta,tb,pure;};
struct Required {V z;I e;};
struct Stencil {
 vector<RootBar> bars[2];vector<Required> points[2][3];const Motion*m;
 void arb(int h,int i,V x,V y,I e,bool rimX,bool rimY,bool pure){
   bars[h].push_back({{h,i,0,x,y,e},rimX,rimY,pure});
   points[h][i].push_back({x,e});points[h][i].push_back({y,e});
 }
 void add(int h,int i,V x,V y,I e,bool rimX2,bool rimY2,bool pure){
   arb(h,i,x,y,e,true,true,pure);
   V u=h?m[i].g(x):m[i].f(x),v=h?m[i].g(y):m[i].f(y);
   arb(1-h,i,u,v,e+m[i].e+2*pad+100,rimX2,rimY2,pure);
 }
 bool beyond(int h,int i,V z,I e,bool trueRim)const{
   if(trueRim)return true;
   V v=h?m[i].g(z):m[i].f(z);
   return (h?sm(v):hm(v))< -(e+m[i].e+2*pad+100);
 }

 struct Cut{ Wing w; int sign;};

 // Interior spot rule on a continuous compulsory physical frontier: if an
 // open opposite-host neighborhood is forced to one label, its inverse is
 // part of that material's OPEN interior, even when the rim root label is
 // the very same one. The two rival exterior facets may vary along the bar.
 static vector<SegRange> both(const vector<SegRange>&a,const vector<SegRange>&b){
   vector<SegRange> z;for(auto p:a)for(auto q:b){
     SegRange r={max(p.l,q.l),min(p.r,q.r)};if(r.l<r.r)z.push_back(r);
   }return z;
 }
 static void normInts(vector<SegRange>&a){
   sort(a.begin(),a.end(),[](auto x,auto y){return x.l<y.l||(x.l==y.l&&x.r<y.r);});
   int n=0;for(auto t:a)if(t.l<t.r){if(!n||a[n-1].r<t.l)a[n++]=t;else a[n-1].r=max(a[n-1].r,t.r);}
   a.resize(n);
 }
 vector<SegRange> xmiss(int h,int i,V a,V b,I e,SegRange ix,int dep)const{
   auto miss=forbidden(h,i,a,b,e,ix,m);
   if(!dep||(miss.size()==1&&miss[0].l<=ix.l&&miss[0].r>=ix.r))return miss;
   V x=h?m[i].g(a):m[i].f(a),y=h?m[i].g(b):m[i].f(b);I ex=e+m[i].e+2*pad+180;
   SegRange live=ix;
   if(!allInside(1-h,x,y,ex+2*pad+160,live))return miss;
   for(int j=0;j<3;j++)if(i!=j){
     // At the other site of a j edge, two strict rival misses force j in
     // that interior; inverse transport forces j also at the present site.
     V u=h?m[j].f(x):m[j].g(x),v=h?m[j].f(y):m[j].g(y);I ey=ex+m[j].e+2*pad+180;
     SegRange w=live;if(!allInside(h,u,v,ey+2*pad+160,w))continue;
     auto l=xmiss(h,(j+1)%3,u,v,ey,w,dep-1);if(l.empty())continue;
     auto r=xmiss(h,(j+2)%3,u,v,ey,w,dep-1);
     auto oc=both(l,r);miss.insert(miss.end(),oc.begin(),oc.end());
   }
   normInts(miss);return miss;
 }
 bool seamWindow(int dep)const{
   for(int h=0;h<2;h++)for(const auto &bar:bars[h]){
     Wing w=bar.w;if((w.a-w.b).norm()<=2*w.err)continue;
     // The actual closed bar is in host h; all transformations below use
     // the published motion error only conditional on a genuine host input.
     for(int i=0;i<3;i++){
       V a=h?m[i].g(w.a):m[i].f(w.a),b=h?m[i].g(w.b):m[i].f(w.b);
       I ex=w.err+m[i].e+2*pad+210;SegRange J;
       if(!allInside(1-h,a,b,ex+2*pad+170,J))continue;
       auto u=xmiss(1-h,(i+1)%3,a,b,ex,J,dep);if(u.empty())continue;
       auto v=xmiss(1-h,(i+2)%3,a,b,ex,J,dep);
       for(auto p:u)for(auto q:v)if(max(p.l,q.l)<min(p.r,q.r))return true;
     }
   }
   return false;
 }

 // Support directions need not be normalized; each coordinate is <= D.
 // Two disjoint connected open materials cannot alternate strict support
 // dominance four times around the circle (compact inner crosscuts).
 // Exact necessary condition for convex hulls of two disjoint connected open
 // materials: their private differences admit a weak straight separator.
 // Distinct mandated closed marks outside the RIVAL CONVEX MASK (not merely
 // outside the rival open material) can thus not have properly crossing chords.
 bool privateHull() const {
   vector<Required> pool[2][3];
   for(int h=0;h<2;h++)for(int i=0;i<3;i++)pool[h][i]=points[h][i];
   auto missing=[&](int h,int i,Required p){
      V v=h?m[i].g(p.z):m[i].f(p.z);
      return (h?sm(v):hm(v)) < -(p.e+m[i].e+2*pad+170);
   };
   const int n=10;
   for(int h=0;h<2;h++)for(int u=0;u<=n;u++)for(int v=0;v<=(h?n:n-u);v++){
      V w=h?Z4[0]+(Z4[1]-Z4[0])*(D*u/n)+(Z4[3]-Z4[0])*(D*v/n):
        m[0].v+(m[1].v-m[0].v)*(D*u/n)+(m[2].v-m[0].v)*(D*v/n);
      Required a={w,90};int k=-1;
      for(int i=0;i<3;i++)if(!missing(h,i,a)){if(k!=-1){k=-2;break;}k=i;}
      if(k==-1)return true;
      if(k<0)continue;
      pool[h][k].push_back(a);
      pool[1-h][k].push_back({h?m[k].g(w):m[k].f(w),90+m[k].e+2*pad+170});
   }
   static vector<V> nd;
   if(nd.empty()){
      int s=3;for(int v=-s;v<s;v++)nd.push_back({D,D*v/s});
      for(int v=s;v>-s;v--)nd.push_back({D*v/s,D});
      for(int v=s;v>-s;v--)nd.push_back({-D,D*v/s});
      for(int v=-s;v<s;v++)nd.push_back({D*v/s,-D});
   }
   for(int h=0;h<2;h++)for(int i=0;i<3;i++)for(int j=0;j<i;j++){
      vector<Required> best[2];
      for(int k=0;k<2;k++){
        int id=k?j:i,other=k?i:j;vector<Required> priv;
        for(auto p:pool[h][id])if(missing(h,other,p))priv.push_back(p);
        if(priv.empty())break;
        const int M=priv.size();vector<int> used(M);
        for(auto u:nd){I top=-100*D;int win=0;
          for(int q=0;q<M;q++){I v=u.dot(priv[q].z)-2*priv[q].e;if(v>top){top=v;win=q;}}
          if(!used[win]){best[k].push_back(priv[win]);used[win]=1;}
        }
      }
      if(best[0].empty()||best[1].empty())continue;
      // Each extremal mark is real regardless of the order of the nominal
      // supports. Test the cyclic candidates as chords, not as known faces.
      // A star polygon, if uncertain, does not affect the proper-cross test.
      auto chord=[&](int k,int a,int b){
          Required p=best[k][a],q=best[k][b];
          return Wing{h,k?j:i,0,p.z,q.z,max(p.e,q.e)};
      };
      for(int k=0;k<2;k++){
        int n1=best[k].size();if(n1<3)continue;
        for(auto q:best[1-k]){
          int pos=1,neg=1;
          for(int t=0;t<n1;t++){int s=wsign(chord(k,t,(t+1)%n1),q.z,q.e);pos&=(s>0);neg&=(s<0);if(!pos&&!neg)break;}
          // If every consecutive chord of a closed polygonal walk sees q
          // strictly on one fixed side, its nonzero winding about q places q
          // strictly inside the convex hull (successive arguments advance
          // in (0,pi), or all in (-pi,0)). No convex ordering hypothesis.
          if(pos||neg)return true;
        }
      }
      int x=best[0].size(),y=best[1].size();if(x<2||y<2)continue;
      for(int a=0;a<x;a++)for(int b=0;b<y;b++)
        if(proper(chord(0,a,(a+1)%x),chord(1,b,(b+1)%y)))return true;
   }
   return false;
 }

 bool rankCalendar()const{
   using Z=__int128; struct HR{I a,b,c;};
   static vector<V> dirs;
   if(dirs.empty()){
     int n=7;for(int t=-n;t<n;t++)dirs.push_back({D,t*D/n});
     for(int t=n;t>-n;t--)dirs.push_back({t*D/n,D});
     for(int t=n;t>-n;t--)dirs.push_back({-D,t*D/n});
     for(int t=-n;t<n;t++)dirs.push_back({t*D/n,-D});
   }
   for(int h=0;h<2;h++){
     vector<V> vert[3];vector<I> lo[3],up[3];
     for(int i=0;i<3;i++){
       vector<HR> rows;
       auto put=[&](auto fn,I err){I c=fn({0,0});rows.push_back({c-fn({D,0}),c-fn({0,D}),c+err});};
       for(int f=0;f<nfaces(h);f++)put([&](V z){return slackN(h,f,z);},200);
       for(int f=0;f<nfaces(1-h);f++)put([&](V z){
          return slackN(1-h,f,h?m[i].g(z):m[i].f(z));},m[i].e+2*pad+250);
       for(size_t u=0;u<rows.size();u++)for(size_t v=0;v<u;v++){
          HR a=rows[u],b=rows[v];Z det=Z(a.a)*b.b-Z(b.a)*a.b;
          if(!det)continue;
          Z x=(Z(a.c)*b.b-Z(b.c)*a.b)*D, y=(Z(a.a)*b.c-Z(b.a)*a.c)*D;
          if(det<0){det=-det;x=-x;y=-y;}
          bool ok=true;for(auto t:rows)if(Z(t.a)*x+Z(t.b)*y>Z(t.c)*D*det){ok=false;break;}
          if(ok)vert[i].push_back({I(x/det),I(y/det)});
       }
       if(vert[i].empty())return true;
       for(auto n:dirs){
         I lower=-20*D,upper=-20*D;
         for(auto p:points[h][i])lower=max(lower,n.dot(p.z)-2*p.e-130);
         for(auto p:vert[i])upper=max(upper,n.dot(p)+6);
         lo[i].push_back(lower);up[i].push_back(upper);
       }
     }
     for(int i=0;i<3;i++)for(int j=0;j<i;j++){
       int start=0,last=0,flips=0;
       for(size_t k=0;k<dirs.size();k++){
         int v=(lo[i][k]>up[j][k])?1:((lo[j][k]>up[i][k])?-1:0);
         if(!v)continue;if(!start)start=v;
         if(last&&last!=v)flips++;last=v;
       }
       if(last&&last!=start)flips++;if(flips>=4)return true;
     }
   }
   return false;
 }
 bool bankCap()const{
   vector<Cut> cc[2][3];
   // Establish global convex support cuts. A label's open interior remains in
   // one of the two chambers of its admissible convex polygon cut by a real seam.
   auto out=[&](int h,int i,V z,I e){
       for(const auto &k:cc[h][i])if(k.sign*wsign(k.w,z,e)<0)return true;
       return false;
   };
   auto inner=[&](int h,int i,V z,I e){
       if((h?hm(z):sm(z))<=e+2*pad)return false;
       V p=h?m[i].g(z):m[i].f(z);
       if((h?sm(p):hm(p))<=e+m[i].e+2*pad)return false;
       for(const auto&k:cc[h][i])if(k.sign*wsign(k.w,z,e)<=0)return false;
       return true;
   };
   vector<vector<int>> used[2];for(int h=0;h<2;h++)used[h].resize(bars[h].size(),vector<int>(3));
   int nc=0;
   for(int it=0;it<2;it++){
    int old=nc;
    for(int h=0;h<2;h++)for(size_t v=0;v<bars[h].size();v++){
     const auto&u=bars[h][v];auto w=u.w;
     if((w.a-w.b).norm()<=2*w.err)continue;
     for(int i=0;i<3;i++){
       if(used[h][v][i]||(!beyond(h,i,w.a,w.err,u.ta)&&!out(h,i,w.a,w.err))
                         ||(!beyond(h,i,w.b,w.err,u.tb)&&!out(h,i,w.b,w.err)))continue;
       bool ok=false;
       for(int j:{4,2,6,1,7,3,5}){
         V z=w.a+(w.b-w.a)*(j*D/8);
         if(inner(h,i,z,w.err+150)){ok=true;break;}
       }
       if(!ok)continue;
       int side=0;for(auto p:points[h][i]){int s=wsign(w,p.z,p.e);
          if(s){if(side*s<0)return true;side=s;}}
       if(!side)continue;
       used[h][v][i]=1;nc++;cc[h][i].push_back({w,side});
       V x=h?m[i].g(w.a):m[i].f(w.a),y=h?m[i].g(w.b):m[i].f(w.b);
       Wing z={1-h,w.id,0,x,y,w.err+m[i].e+2*pad+180};cc[1-h][i].push_back({z,side*m[i].s});
     }
    }
    if(nc==old)break;
   }
   if(!nc)return false;
   for(int h=0;h<2;h++)for(int i=0;i<3;i++)for(auto p:points[h][i])if(out(h,i,p.z,p.e))return true;
   // Recheck open density using these closed support half-planes, not just
   // the two initial true polygon masks. This is an upper relaxation of R8.
   auto edge=[&](auto&&self,int h,int i,V z,I e,int lev)->Wt{
     if(out(h,i,z,e))return {0,0};
     V p=h?m[i].g(z):m[i].f(z);I f=e+m[i].e+pad+120;
     I mar=h?sm(p):hm(p);if(mar< -f||out(1-h,i,p,f))return {0,0};
     if(!lev)return {0,1};
     int lo=mar>f?1:0,up=1;for(int j=0;j<3;j++)if(i!=j){
      auto t=self(self,1-h,j,p,f,lev-1);lo-=t.hi;up-=t.lo;
     }
     return {max(0,lo),max(0,up)};
   };
   auto test=[&](int h,V z,I e){
      if((h?hm(z):sm(z))<=e+2*pad)return false;
      int l=0,v=0;for(int i=0;i<3;i++){
          auto t=edge(edge,h,i,z,e,2);if(t.lo>t.hi)return true;l+=t.lo;v+=t.hi;
      }return l>1||v<1;
   };
   for(int h=0;h<2;h++)for(int k=0;k<3;k++)for(auto p:points[h][k])if(test(h,p.z,p.e+100))return true;
   for(int h=0;h<2;h++)for(int j=-5;j<=5;j++)for(int k=-5;k<=5;k++)
      if(test(h,{j*D/5,k*D/5},80))return true;
   return false;
 }
 bool dead()const{
   for(int h=0;h<2;h++)for(size_t z=0;z<bars[h].size();z++){
      auto u=bars[h][z];Wing w=u.w;
      if((w.b-w.a).norm()<=2*w.err)continue;
      // One pure root rules out a proper crossing by any actual seam arc.
      for(size_t q=0;q<z;q++)if((u.pure||bars[h][q].pure)&&proper(w,bars[h][q].w))return true;
      for(int i=0;i<3;i++){
        if(!beyond(h,i,w.a,w.err,u.ta)||!beyond(h,i,w.b,w.err,u.tb))continue;
        const auto&v=points[h][i];int n=v.size();vector<int> signs(n);
        for(int r=0;r<n;r++)signs[r]=wsign(w,v[r].z,v[r].e);
        for(int k=0;k<n;k++)if(signs[k]>0)for(int l=0;l<n;l++)if(signs[l]<0){
           Wing s={h,i,0,v[k].z,v[l].z,max(v[k].e,v[l].e)};
           if(wsign(s,w.a,w.err)*wsign(s,w.b,w.err)==-1)return true;
        }
      }
   }
   return false;
 }
};
bool maskRelative(const Motion m[],I W){
 const auto has=[](int i,int k){return(k+4-fr[i])%4<nz[i];};
 int a=has(1,0)?1:2,c=3-a, j0=m[0].s==1?1:2;Stencil t;t.m=m;
 // Exact compulsory points (the three square tip landings and their paired source tips).
 for(int i=0;i<3;i++){
    t.points[0][i].push_back({m[i].v,40});t.points[1][i].push_back({m[i].y,m[i].e+pad});
    for(int j=0;j<3;j++)if(j!=i){
       int r=terminalPure[i][j];if(r<=12)continue;
       // Strict prefix is isolated from the third material (no opposite contact)
       // and from the connected genuine j-suffix. Endpoints are only asserted closed.
       V y=mixPoint(m[i].v,m[j].v,r-8);
       t.add(0,i,m[i].v,y,150,i==0,i==0&&j==j0,true);
    }
 }
 t.add(0,j0,m[0].g(Z4[1]),m[j0].v,m[0].e+2*pad+140,false,false,true);
 auto addQ=[&](int i,int k,int l,int frac,bool pur){
   if(frac<=10)return;
   V w=frac>=MESH?Z4[l]:mixPoint(Z4[k],Z4[l],frac-6);
   // In the anchored chart the A,B facet under inverse map 0 is the true source side.
   bool sp=i==0&&((k==0&&l==1)||(k==1&&l==0));
   t.add(1,i,Z4[k],w,140,sp||(i==0&&k==0),sp||(frac>=MESH&&i==0&&l==0),pur);
 };
 int depth=W>D/19?3:W>D/32?4:W>D/55?5:6;
 for(int side=0;side<2;side++){
   int i=side?a:0,k=side?3:1;
   int L=initial(continuum(1,i,Z4[0],Z4[k],5,depth,m));
   if(L==MESH)L+=initial(continuum(1,i,Z4[k],Z4[2],5,depth,m));
   int T=MESH+terminal(continuum(1,c,Z4[k],Z4[2],5,depth,m));
   if(T==MESH)T=terminal(continuum(1,c,Z4[0],Z4[k],5,depth,m));
   if(L+2<T)return true;
   // The other rim donor leaves A down the other side and misses C. Its connected
   // physical rim trace cannot be anywhere on this open A-k-C route.
   addQ(i,0,k,min(MESH,T),true); if(T>MESH)addQ(i,k,2,T-MESH,true);
   addQ(c,2,k,min(MESH,2*MESH-L),true);if(L<MESH)addQ(c,k,0,MESH-L,true);
 }
 if(t.dead()||(W<D/18&&t.privateHull())||(W<D/12&&t.rankCalendar())||t.seamWindow(W<D/28?1:0)||(W<D/14&&t.bankCap()))return true;Stencil base=t;
 for(int B:{0,c})if(B==0||has(B,1))for(int D0:{a,c})if(has(D0,3)){
   t=base;
   // Any one owner of the middle corner gives the whole closed facet on its side.
   addQ(B,B==c?2:0,1,MESH,false); addQ(D0,D0==c?2:0,3,MESH,false);
   if(!t.dead()&&(W>=D/18||!t.privateHull())&&(W>=D/12||!t.rankCalendar())&&!t.seamWindow(W<D/28?1:0)&&(W>=D/14||!t.bankCap()))return false;
 }
 return true;
}

int runmode, extraDepth=0,extraBits=0;
void search_gate(Box B,Stats&st,int d,int stop){
 if(d==7){if(visited++%parts!=part)return;owned++;}
 st.depth=max(st.depth,d); st.nodes++;
 if(d<30||d%3==0){if(!reduce_box(B)){st.h++;return;}}
 if(d>=7){
   Motion m[3];I W=0;for(int i=0;i<3;i++){build(i,B,m[i]);W=max(W,m[i].e);}
   if(d>=18&&anyStarProof(m,st,W,d))return;
   if(W<=D/3&&((W<D/5&&redundantSquareMask(m))||packetFail(runmode,m,W)||(W<D/12&&maskRelative(m,W))||(W<D/5&&pureFrontiers(B,m,W))||(W<D/8&&inverseCross(m,W))||gateFail(runmode,B,m,W)||(d%3==0&&W<D/9&&genuineTriplesMissing(m,W)))){++gateLeaves;st.two++;return;}
   // valid() repeats some safe contractions; the two may simply be
   // interleaved (all upper rows remain enclosures on every smaller box).
   if(!valid(B,st,d))return;
 }
 if(d>=stop){st.print();for(auto k:B.p)printf("%lld ",(long long)k.mid()); puts("");exit(1);}
 int k=0;I best=-1;for(int i=0;i<9;i++){I w=B.p[i].w()*(i%3==0?2:1);if(w>best){best=w;k=i;}}
 Range old=B.p[k];if(best<=2){st.live++;return;}
 int route=(d>=7&&d<7+extraDepth)?(extraBits>>(d-7))&1:-1;
 B.p[k].hi=old.mid();if(route!=1)search_gate(B,st,d+1,stop);
 B.p[k]={old.mid(),old.hi};if(route!=0)search_gate(B,st,d+1,stop);
}

int main(int argc,char**argv){
 if(argc!=3&&argc!=5&&argc!=7)return 2;
 int mode=stoi(argv[1]),signs=stoi(argv[2]);
 if(mode<0||mode>=5||signs<0||signs>=8)return 2;
 static const int list[5][2]={{4,10},{6,11},{10,11},{8,10},{9,11}};
 init(); Box B={}; if(argc==7){extraDepth=stoi(argv[5]);extraBits=stoi(argv[6]);if(extraDepth<0||extraDepth>17||extraBits<0||extraBits>=(1<<extraDepth))return 2;}part=argc>=5?stoi(argv[3]):0;parts=argc>=5?stoi(argv[4]):1;if(part<0||parts<1||part>=parts||parts>128)return 2;Stats st;
 for(int i=0;i<3;i++){
    const int code=i?list[mode][i-1]:9,n=code/4,k=code%4;
    nz[i]=n; fr[i]=k; E5[i]=n==1?Z4[k]:N[k];
    if(n==2){X[i]={H,H};Y[i]={-2*H,0};vm[i]=4641018;}
    else {X[i]={D,0};Y[i]={-D,D};vm[i]=13290495;}
    B.s[i]=signs>>i&1?-1:1;
    B.p[3*i]={-vm[i],vm[i]};B.p[3*i+1]=B.p[3*i+2]={0,D};
 }
 B.p[0]={4641015,4641018};B.p[1]={4226496,4226499};B.p[2]={0,0};
 runmode=mode;search_gate(B,st,0,86);
 printf("%d %d %d %d %lld %lld %lld ",mode,signs,part,parts,visited,owned,(long long)gateLeaves);st.print();
 return st.live==0?0:1;
}