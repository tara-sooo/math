// Horizontal-sided hexagon. Exact interval exclusion; no unresolved box discarded.
#include <bits/stdc++.h>
using namespace std;using I=int64_t;using W=__int128_t;constexpr I Q=1LL<<24;
I fl(W a,W b){assert(b>0);return a>=0?a/b:-((-a+b-1)/b);} I ce(W a,W b){return -fl(-a,b);} I rt(W a){assert(a>=0);I v=sqrt((long double)a);while((W)(v+1)*(v+1)<=a)++v;while((W)v*v>a)--v;return v;}
struct R{I l,h;}; R add(R x,R y){return{x.l+y.l,x.h+y.h};}R neg(R x){return{-x.h,-x.l};}R sub(R x,R y){return add(x,neg(y));}R point(I x){return{x,x};}R ab(R x){return{max({x.l,-x.h,(I)0}),max(-x.l,x.h)};}R clip(R x,R y){return{max(x.l,y.l),min(x.h,y.h)};}
I rt3=rt(3*(W)Q*Q);
struct Width{
 int m,k;I u,other;bool hex,upper; // if square shape uses u, denominator uses other.
 I eval(I r,int sign)const{I v=abs(r);if(hex){I H=m*Q/2;if(v>H||(v==H&&((r>0&&sign>0)||(r<0&&sign<0))))return 0;W n=2*(W)m*Q-2*(W)v;return upper?ce(n,m):fl(n,m);} I h=min({(I)k*Q,u,max((I)0,(k*Q+u)/2-v)});W n=3*(W)m*Q*h;W den=2*(W)k*other;return upper?ce(n,den):fl(n,den);}
 vector<I> breaks()const{if(hex)return{-m*Q/2,0,m*Q/2};I H=(k*Q+u)/2,K=abs(k*Q-u)/2;return{-H,-K,K,H};}
};
struct A{vector<I> pl,ph,sl,sh;};
// All prefix/suffix extrema over offset x, outward rounded. Translation x->x+1 makes prefix nondecreasing and suffix nonincreasing, so just first/last unit suffice.
void ranges1(Width const&w,R x,int sign,int L,A &a,bool up){int len=2*L+1;auto& p=up?a.ph:a.pl;auto& s=up?a.sh:a.sl;I init=up?INT64_MIN:INT64_MAX;p.assign(len,init);s.assign(len,init);
 vector<pair<I,int>> pts;
 auto addband=[&](I lo,I hi){pts.emplace_back(lo,-1);pts.emplace_back(lo,1);pts.emplace_back(hi,-1);pts.emplace_back(hi,1);for(I b:w.breaks())for(I j=ce(lo-b,Q);j<=fl(hi-b,Q);j++){I v=b+j*Q;pts.emplace_back(v,-1);pts.emplace_back(v,1);}};
 if(x.l==x.h)pts.emplace_back(x.l,sign);else {addband(x.l,min(x.h,x.l+Q));addband(max(x.l,x.h-Q),x.h);}sort(pts.begin(),pts.end());pts.erase(unique(pts.begin(),pts.end()),pts.end());vector<I> z(len);
 for(auto [v,sg]:pts){I sum=0;for(int j=0;j<len;j++){z[j]=w.eval((j-L)*Q+v,sg);sum+=z[j];p[j]=up?max(p[j],sum):min(p[j],sum);}sum=0;for(int j=len-1;j>=0;j--){sum+=z[j];s[j]=up?max(s[j],sum):min(s[j],sum);}}
}
struct Geom{
 int m,k;I ul,uu,H;R Wd;Width pl,ph,ql,qh;
 Geom(int M,int K):m(M),k(K){H=m*Q/2;W radlo=(W)rt3*m*m*Q/2-(W)k*k*Q*Q,radhi=(W)(rt3+1)*m*m*Q/2-(W)k*k*Q*Q;ul=rt(radlo)&~1LL;uu=(rt(radhi)+2)&~1LL;assert(ul>0&&uu>=ul);Wd={(k*Q+ul)/2,(k*Q+uu)/2};pl={m,k,0,0,true,false};ph={m,k,0,0,true,true};ql={m,k,ul,uu,false,false};qh={m,k,uu,ul,false,true};}
 bool edge(R c,R C)const{
  // extent upper bounds and forced full horizontal edges. Normalized widths in physical units.
  // Actual source/target support inclusion envelopes.
  if(C.l+Wd.l>max(c.h+H+Q,-c.l+H)||C.h-Wd.l<min(c.l-H,-c.h-H))return true;
  if(c.l+H>max(C.h+Wd.h,-C.l+Wd.h)||c.h-H<min(C.l-Wd.h-Q,-C.h-Wd.h))return true;
  auto wmax=[&](R r){return qh.eval(ab(r).l,0);};
  R top=add(c,point(H)),bot=sub(c,point(H));
  for(R edge:{top,bot}){if(wmax(sub(edge,C))+wmax(sub(add(edge,point(Q)),C))+wmax(sub(neg(edge),C))<Q)return true;}
  if(c.l>=0&&wmax(sub(top,C))<Q)return true;
  if(c.h<=-Q/2&&wmax(sub(add(bot,point(Q)),C))<Q)return true;
  // Even |y| RMS and exact second-moment bound (variance normalized by d^2).
  // handled elsewhere; no numerical tests.
  return false;
 }
 bool flux(R c,R C,int which,int sign)const{
  R t,off[4];if(which<3){t=point(which*Q/4);off[0]=sub(t,c);off[1]=add(t,c);off[2]=sub(t,C);off[3]=add(t,C);}else if(which<5){I v=(which==3?H:0);t=add(c,point(v));off[0]=point(v);off[1]=add(add(c,c),point(v));off[2]=sub(t,C);off[3]=add(t,C);}else{R v=which==5?Wd:neg(Wd);t=add(C,v);off[0]=sub(t,c);off[1]=add(t,c);off[2]=v;off[3]=add(add(C,C),v);}
  I shift=fl((W)t.l+t.h,2*Q)*Q;int L=0;for(int j=0;j<4;j++){off[j]=sub(off[j],point(shift));L=max(L,(int)ce(ab(off[j]).h+(j<2?H:Wd.h),Q)+2);}
  A a[4];for(int j=0;j<4;j++){ranges1(j<2?pl:ql,off[j],sign,L,a[j],false);ranges1(j<2?ph:qh,off[j],sign,L,a[j],true);}
  auto cap=[&](int j,int n){R r=add(off[j],point((n-L)*Q));I dist=ab(r).l;return (j<2?ph:qh).eval(dist, r.l==r.h?(r.l<0?-sign:sign):0);};
  int len=2*L+1;for(int i=0;i+1<len;i++){I lo=max(a[0].pl[i]+a[1].pl[i]-a[2].ph[i]-a[3].ph[i],a[2].sl[i+1]+a[3].sl[i+1]-a[0].sh[i+1]-a[1].sh[i+1]);I hi=min(a[0].ph[i]+a[1].ph[i]-a[2].pl[i]-a[3].pl[i],a[2].sh[i+1]+a[3].sh[i+1]-a[0].sl[i+1]-a[1].sl[i+1]);if(lo>hi||lo>min(cap(0,i),cap(2,i+1))||hi<-min(cap(1,i+1),cap(3,i)))return true;}return false;
 }
};
struct Box{R c,e;};
int main(int argc,char**argv){assert(argc>=2);int resolution=argc>2?atoi(argv[2]):32;int maxm=argc>3?atoi(argv[3]):242;int minm=argc>4?atoi(argv[4]):2;ifstream f(argv[1]);string l;getline(f,l);long long nt=0,ar=0,boxes=0,leaves=0,geoms=0;cout<<"m,k,sh,ss,c_lo,c_hi,e_lo,e_hi\n";while(getline(f,l)){replace(l.begin(),l.end(),',',' ');istringstream is(l);int m,k;is>>m>>k;if(m>maxm||m<minm)continue;nt++;if(3*(W)k*k*k*k*m*m*m*m>4*((W)k*k*k*k+9*(W)m*m)*((W)k*k*k*k+9*(W)m*m))continue;ar++;Geom g(m,k);bool kept=false;long long B=0,V=0;for(int sh:{-1,1})for(int ss:{-1,1}){vector<Box> st;I Cmax=g.Wd.h+Q/2;if(m%2){for(I c=Q/4;c<=Cmax;c+=Q/2)st.push_back({point(c),{-Q,Q}});}else st.push_back({{0,Cmax},{-Q,Q}});while(!st.empty()){Box b=st.back();st.pop_back();B++;R q=clip(add(add(b.c,sub(point(g.H),g.Wd)),b.e),{0,g.H+g.Wd.h});if(q.l>q.h||b.c.l+q.l>g.H+g.Wd.h)continue;R ch=sh==1?b.c:neg(b.c),cs=ss==1?q:neg(q);if(g.edge(ch,cs))continue; // use full tests once boxes moderately small; weak tests earlier
 bool ex=false;for(int w:{3,0,2,1,4,5,6}){for(int sg:{-1,1})if(g.flux(ch,cs,w,sg)){ex=true;break;}if(ex)break;}if(ex)continue;
 I cw=b.c.h-b.c.l,ew=b.e.h-b.e.l;if(max(cw,ew)<=Q/resolution){cout<<m<<','<<k<<','<<sh<<','<<ss<<','<<b.c.l<<','<<b.c.h<<','<<b.e.l<<','<<b.e.h<<'\n';V++;kept=true;continue;}Box bb=b;R *r=cw>=ew?&b.c:&b.e,*s=cw>=ew?&bb.c:&bb.e;I mid=(r->l+r->h)/2;r->h=mid;s->l=mid;st.push_back(b);st.push_back(bb);}}
 boxes+=B;leaves+=V;geoms+=kept;cerr<<m<<','<<k<<" boxes="<<B<<" leaves="<<V<<" geoms="<<geoms<<"\n";
 }cerr<<"TOTAL candidates="<<nt<<" after_edge="<<ar<<" boxes="<<boxes<<" survivor_boxes="<<leaves<<" geoms="<<geoms<<"\n";}
