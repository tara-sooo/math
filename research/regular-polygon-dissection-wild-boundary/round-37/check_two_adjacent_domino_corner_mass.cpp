// Two actual adjacent full square sides, A=0 and B=1; C slot at the corner 2. Circumradius-one charts.
#define main closed_apices_base_main
#include "check_square_closed_apices.cpp"
#undef main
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

V mix(V a,V b,int t){return a+(b-a)*(I(t)*D/MESH);}
struct Arm2{int tag,i,side; V a,b;bool accessibleA,accessibleB,pure;};
I slack2(int h,int side,V x){return h?H-N[side].dot(x):R/2+E[side].dot(x);}
bool cuts2(const Motion m[],I W){
 int depth=W>D/9?2:W>D/18?3:W>D/31?4:W>D/49?5:6;
int wd=W>D/16?2:W>D/28?3:W>D/48?4:5;
 auto qwt=[&](int tag,int lab,V p,I e,int w){auto v=weight(tag,lab,p,e,wd,m);return w<v.lo||w>v.hi;};
 for(int i=0;i<3;i++){int q=i==0?1:i==1?3:2;if(qwt(0,i,m[i].v,100,2)||qwt(1,i,Z4[q],70,3))return true;
  if(!seam_edge(1,i,Z4[q],70,depth,true,m)||!seam_edge(0,i,m[i].v,100,depth,true,m))return true;
  // fixed inscribed source pocket, axis inward; for r<=3/40 the center is exclusively i (L-2>1/7).
  for(int rr:{D/40,3*D/40})if(qwt(0,i,m[i].v-E[i]*rr,130,12))return true;
 }
 {auto a=weight(1,0,Z4[0],60,wd,m),b=weight(1,1,Z4[0],60,wd,m);if(a.lo+b.lo>3||a.hi+b.hi<3)return true;
  for(int i=0;i<2;i++)if(!seam_edge(1,i,Z4[0],60,depth,true,m))return true;}
 // All current charts are nonapex holdings of corner 0 for 0 and 1; the uniform opposite-corner proof protects this corner-2 disk.
 if(qwt(1,2,Z4[2]*(D-20000),150,12))return true;
 vector<Arm2> arm;
 auto packet=[&](int tag,int i,V a,V b){return continuum(tag,i,a,b,160,depth,m);};
 auto add=[&](int tag,int i,int facet,V a,V b,int length,bool end,bool pure){
     if(length<9)return; if(length<MESH){b=mix(a,b,length-4);end=false;}arm.push_back({tag,i,facet,a,b,true,end,pure});
 };
 auto switches=[&](int tag,int i,int j,int facet,V a,V b){
   auto ia=packet(tag,i,a,b),jb=packet(tag,j,a,b);int U=initial(ia),L0=terminal(jb);if(U+3<L0)return false;
   add(tag,i,facet,a,b,L0,false,true);add(tag,j,facet,b,a,MESH-U,false,true);return true;
 };
 for(int i=0;i<3;i++){int j=(i+1)%3; if(!switches(0,i,j,3-i-j,m[i].v,m[j].v))return true;}
 // Any precise rim interval before the earliest possible opponent switch is exclusive to its
 // designated label except perhaps its far endpoint. On the triangle use zero opposite contacts.
 // On square BC only labels 0/2, on DC only 1/2, by the actual connected rim traces.
 if(!switches(1,0,2,1,Z4[1],Z4[2])||!switches(1,1,2,2,Z4[3],Z4[2]))return true;
 for(int i=0;i<2;i++){int k=i?3:1,side=i?3:0,j=1-i;V a=Z4[k],b=Z4[0];
   auto pa=packet(1,i,a,b);if(!complete(pa))return true;
   add(1,i,side,a,b,MESH,false,false); // complete, inner-shared BL endpoint not known accessible
   auto pb=packet(1,j,b,a);int U=initial(pb); // other actual trace starts at BL and is connected on this edge
   add(1,i,side,a,b,MESH-U,false,true);
 }
 for(auto a:arm)if(a.pure){for(int t:{1,2,3}){V z=a.a+(a.b-a.a)*(D*t/4);if(qwt(a.tag,a.i,z,220,6))return true;}}
 for(auto a:arm)for(auto b:arm)if(a.tag==b.tag&&a.i<b.i){
    int tag=a.tag;const Motion&f=m[a.i],&g=m[b.i];auto move=[&](const Motion&m,V p){return tag?m.g(p):m.f(p);};
    auto back=[&](const Motion&m,V p){return tag?m.f(p):m.g(p);};
    V a0=move(f,a.a),a1=move(f,a.b),b0=move(g,b.a),b1=move(g,b.b);
    I t=f.e+g.e+4*max(f.delta,g.delta)+8*pad+400;
    I x0=slack2(tag,b.side,back(g,a0)),x1=slack2(tag,b.side,back(g,a1));
    I y0=slack2(tag,a.side,back(f,b0)),y1=slack2(tag,a.side,back(f,b1));
    if(!((x0>t&&x1< -t)||(x0< -t&&x1>t))||!((y0>t&&y1< -t)||(y0< -t&&y1>t)))continue;
    if(a.pure||b.pure||(x0>0?a.accessibleA:a.accessibleB)||(y0>0?b.accessibleA:b.accessibleB))return true;
 }
 return false;
}
void rec2(Box B,Stats&st,int dep,int stop){
 st.nodes++;st.depth=max(st.depth,dep);if(!reduce_box(B)){++st.h;return;}
 Motion m[3];I W=0;for(int i=0;i<3;i++){build(i,B,m[i]);W=max(W,m[i].e);}
 if(W<D/15&&dep%3==0&&genuineTriplesMissing(m,W)){++st.two;return;}
 if(W<=D/4&&cuts2(m,W)){++st.two;return;}
 if(W<=D/4&&!valid(B,st,dep+7))return;
 if(dep>=stop){st.live++;return;}int k=0;I best=-1;for(int i=0;i<9;i++){I w=B.p[i].w()*(i%3==0?2:1);if(w>best){k=i;best=w;}}
 if(best<=2){++st.live;return;}Range x=B.p[k];B.p[k].hi=x.mid();rec2(B,st,dep+1,stop);B.p[k]={x.mid(),x.hi};rec2(B,st,dep+1,stop);
}
int main(int ac,char**av){if(ac!=7)return 2;int sign=atoi(av[1]),cCode=atoi(av[2]),lo=atoi(av[3]),hi=atoi(av[4]),stop=atoi(av[5]),gap=atoi(av[6]);if(sign<0||sign>7||(cCode!=6&&cCode!=9&&cCode!=10)||lo>hi||stop<0||stop>80||gap<0||gap>=D)return 2;
 init();Box B={};for(int i=0;i<3;i++){int cd=i==0?8:(i==1?11:cCode);nz[i]=cd/4;fr[i]=cd%4;E5[i]=nz[i]==1?Z4[fr[i]]:N[fr[i]];if(nz[i]==2){X[i]={H,H};Y[i]={-2*H,0};vm[i]=4641018;}else{X[i]={D,0};Y[i]={-D,D};vm[i]=13290495;}B.s[i]=(sign>>i&1)?-1:1;B.p[3*i]={-vm[i],vm[i]};B.p[3*i+1]=B.p[3*i+2]={0,D};if(i<2)B.p[3*i]={lo,hi};if(i==2&&gap>0&&nz[i]==2)B.p[3*i]={-vm[i],-vm[i]+gap};}
 Stats st;rec2(B,st,0,stop);printf("%d %d %d %d %d %d ",sign,cCode,lo,hi,stop,gap);st.print();return st.live?1:0;}
