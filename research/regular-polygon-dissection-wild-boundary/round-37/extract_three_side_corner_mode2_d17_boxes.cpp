// Reproduce outer enclosure of a d7/d10 corner-mode2/sign0 region; no old leaf search is necessary.
// Use with header check_square_closed_apices.cpp fixed 077966d721500b96a007e735a8cf4e0d8cefdcfc.
#define main oldClosedMain
#include "check_square_closed_apices.cpp"
#undef main
int runmode,extraDepth=0,extraBits=0;
void search_gate(Box B,Stats&st,int d,int stop){
 if(d==7){if(visited++%parts!=part)return;owned++;}
 st.depth=max(st.depth,d);st.nodes++;
 if(d<30||d%3==0){if(!reduce_box(B)){st.h++;return;}}
 if(d>=7){
  if(d<30||d%3==0){if(!reduce_box(B)){st.h++;return;}}
  if(d==17){printf("raw 17 ");for(auto k:B.p)printf("%lld %lld ",k.lo,k.hi);puts("");}
 }
 if(d==17)return;
 int k=0;I best=-1;for(int i=0;i<9;i++){I w=B.p[i].w()*(i%3==0?2:1);if(w>best){best=w;k=i;}}
 Range old=B.p[k];if(best<=2){st.live++;return;}
 int route=(d>=7&&d<7+extraDepth)?(extraBits>>(d-7))&1:-1;
 B.p[k].hi=old.mid();if(route!=1)search_gate(B,st,d+1,stop);
 B.p[k]={old.mid(),old.hi};if(route!=0)search_gate(B,st,d+1,stop);
}
I gateLeaves;
int main(int argc,char**argv){
 if(argc!=3&&argc!=5&&argc!=7)return 2;
 int mode=stoi(argv[1]),signs=stoi(argv[2]);
 if(mode!=2||signs!=0||argc!=7)return 2;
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