// Continuous small-period proper-nondiscrete exclusion via exact R8 enclosures.
#define main r8_angular_main
#include "../round-08/hex_refine.cpp"
#undef main
#include <chrono>

struct Node{B b;I hint;};
static bool signed_refined(const Shape& a,const Shape& b,I d,const std::vector<I>& radius){
  for(int sign=0;sign<4;sign++){
    Shape A=sign&1?refl(a):a,T=sign&2?refl(b):b;
    bool fail=support(A,T,d);
    if(!fail)for(I r:radius)if(signedcut(A,T,d,r)){fail=true;break;}
    if(!fail){
      std::vector<I> ep{0};
      for(Shape z:{A,T})for(int k=0;k<z.n;k++){
        I y=z.v[k];
        ep.push_back(y);ep.push_back(-y);ep.push_back(y+d);ep.push_back(y-d);
      }
      std::sort(ep.begin(),ep.end());ep.erase(std::unique(ep.begin(),ep.end()),ep.end());
      for(size_t i=0;i<ep.size()&&!fail;i++)
        for(size_t j=i+1;j<ep.size();j++)
          if(intervalcut(A,T,d,ep[i],ep[j])){fail=true;break;}
    }
    if(!fail)return false;
  }
  return true;
}
// Test at radii r=c_H+ell, so the common signed center variable cancels
// exactly at the positive endpoints. Shape h0,s0 are centered.
struct CI{I l,h;};
static I band_lo(const Shape& z,CI l,CI h){
    return band(z,l.h+z.e,h.l-z.e);
}
static I band_hi(const Shape& z,CI l,CI h){
    return band(z,l.l-z.e,h.h+z.e);
}
static bool anchored(const B& b,const Shape& h0,const Shape& s0,I d,I ell){
    I hz=maxabs(h0)-maxabs(s0), err=h0.e+s0.e;
    CI c{b.l[0],b.u[0]}, z{hz+b.l[2]-err,hz+b.u[2]+err};
    CI lp{-2*c.h-ell,-2*c.l-ell}, hp{ell,ell};
    CI lq{lp.l-z.h,lp.h-z.l}, hq{ell-z.h,ell-z.l};
    CI lpwide{lp.l-d,lp.h-d}, hpwide{ell+d,ell+d};
    CI lqwide{lq.l-d,lq.h-d}, hqwide{hq.l+d,hq.h+d};
    return band_lo(h0,lp,hp)>band_hi(s0,lqwide,hqwide)+4 ||
           band_lo(s0,lq,hq)>band_hi(h0,lpwide,hpwide)+4;
}
int main(int argc,char**argv){
  bool anchors=!(argc>1&&std::string(argv[argc-1])=="base");
  int nc=argc-(anchors?0:1);
  if(nc!=4&&nc!=6){std::fprintf(stderr,"usage: small_gap den cap inherited_mask.csv [i0 i1] [base]\n");return 2;}
  int den=std::atoi(argv[1]),cap=std::atoi(argv[2]);constexpr int Bins=64;
  int i0=nc==6?std::atoi(argv[4]):0, i1=nc==6?std::atoi(argv[5]):Bins/2;
  if(den<1||cap<1||i0<0||i1>Bins/2||i0>=i1)return 2;
  I d=ce(Q,den);
  bool old[Bins/2][3*Bins/4]={},seen[Bins/2][3*Bins/4]={};
  std::ifstream mask(argv[3]);std::string str;
  if(!std::getline(mask,str))return 2;
  int count=0;
  while(std::getline(mask,str)){
    std::replace(str.begin(),str.end(),',',' ');
    std::istringstream s(str);int de,b,i,j,n;std::string st;
    if(!(s>>de>>b>>i>>j>>st>>n)||b!=Bins||i<0||i>=Bins/2||j<0||j>=3*Bins/4||
      seen[i][j]||(st!="excluded"&&st!="retained"))return 2;
    seen[i][j]=true;count++;
    if(de<=den&&st=="excluded")old[i][j]=true;
  }
  if(count!=(Bins/2)*(3*Bins/4))return 2;
  std::vector<I> coarse,fine;
  for(I x=Q/32;x<=4*Q;x+=Q/32)coarse.push_back(x);
  for(I x=Q/128;x<=4*Q;x+=Q/128)if(x%(Q/32)!=0)fine.push_back(x);
  long long examined=0;int excluded=0,retained=0,inherited=0;
  std::printf("den,bin_scale,hex_bin,square_bin,status,tested\n");
  for(int i=i0;i<i1;i++)for(int j=0;j<3*Bins/4;j++){
    if(old[i][j]){
      ++excluded;++inherited;
      std::printf("%d,%d,%d,%d,excluded,0\n",den,Bins,i,j);
      continue;
    }
    B b{};
    b.u[0]=3*Q;b.l[2]=-d;b.u[2]=d;
    b.l[1]=i*Q/Bins;b.u[1]=(i+1)*Q/Bins;
    b.l[3]=j*Q/Bins;b.u[3]=(j+1)*Q/Bins;
    std::vector<Node> stack{{b,Q/2}};
    int checked=0;bool keep=false;
    while(!stack.empty()){
      if(checked>=cap){keep=true;break;}
      Node z=stack.back();stack.pop_back();++checked;
      B& a=z.b;
      if(!moment_shrink(a,d))continue;
      B K=a;K.l[0]=K.u[0]=K.l[2]=K.u[2]=0;
      Shape h0=shape(K,0,6),s0=shape(K,1,6);
      I H=maxabs(h0),S=maxabs(s0),err=h0.e+s0.e;
      B bounds=a;
      bounds.l[2]=std::max(I(0),a.l[0]+H-S+a.l[2]-err);
      bounds.u[2]=std::min(3*Q,a.u[0]+H-S+a.u[2]+err);
      if(bounds.l[2]>bounds.u[2])continue;
      Shape h=shape(bounds,0,6),s=shape(bounds,1,6);
      bool bad=quick(h,s,d)||check(h,s,d,z.hint);
      if(!bad&&anchors){
        for(Shape v:{h0,s0}){
          for(int k=0;k<v.n;k++)if(anchored(a,h0,s0,d,llabs(v.v[k]))){bad=true;break;}
          if(bad)break;
        }
      }
      if(!bad&&anchors)for(I ell=0;ell<=2*Q;ell+=Q/32)if(anchored(a,h0,s0,d,ell)){bad=true;break;}
      if(!bad)for(Shape w:{h,s}){
        for(int k=0;k<w.n;k++){
          I r=llabs(w.v[k]);if(check(h,s,d,r)){bad=true;z.hint=r;break;}
        }
        if(bad)break;
      }
      if(!bad)for(I r:coarse)
         if(check(h,s,d,r)){bad=true;z.hint=r;break;}
      if(!bad&&h.e+s.e<Q/16&&signedall(h,s,d,coarse))bad=true;
      if(!bad&&h.e+s.e<Q/64)for(I r:fine)
        if(check(h,s,d,r)){bad=true;z.hint=r;break;}
      if(!bad&&h.e+s.e<Q/256&&signed_refined(h,s,d,coarse))bad=true;
      if(bad)continue;
      int dim=0;I wide=-1;
      for(int k=0;k<4;k++){I u=(a.u[k]-a.l[k])*(k==1?2:k==3?3:1);
         if(u>wide){dim=k;wide=u;}}
      if(wide<Q/131072){keep=true;break;}
      I mid=(a.u[dim]+a.l[dim])/2;
      if(mid==a.u[dim]||mid==a.l[dim]){keep=true;break;}
      B y=a;a.u[dim]=mid;y.l[dim]=mid;
      stack.push_back({a,z.hint});stack.push_back({y,z.hint});
    }
    examined+=checked;if(keep)++retained;else ++excluded;
    std::printf("%d,%d,%d,%d,%s,%d\n",den,Bins,i,j,keep?"retained":"excluded",checked);
    std::fflush(stdout);
  }
  std::fprintf(stderr,"GAP den=%d excluded=%d retained=%d inherited=%d checked=%lld\n",
               den,excluded,retained,inherited,examined);
}
