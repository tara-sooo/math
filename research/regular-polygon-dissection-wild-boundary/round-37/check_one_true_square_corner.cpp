// One true square-corner tip, normalized by dihedral symmetry. Compile this file.
// The complete Round 37 closed-apex verifier is reused unchanged.
#define main standard_square_verifier_main
#include "check_square_closed_apices.cpp"
#undef main
int main(int argc,char**argv){
 if(argc!=3)return 2;
 int mode=stoi(argv[1]),signs=stoi(argv[2]);
 if(mode<0||mode>=5||signs<0||signs>=8)return 2;
 static const int list[5][2]={{4,10},{6,11},{10,11},{8,10},{9,11}};
 init(); Box B={}; part=0;parts=1;Stats st;
 for(int i=0;i<3;i++){
    const int code=i?list[mode][i-1]:9,n=code/4,k=code%4;
    nz[i]=n; fr[i]=k; E5[i]=n==1?Z4[k]:N[k];
    if(n==2){X[i]={H,H};Y[i]={-2*H,0};vm[i]=4641018;}
    else {X[i]={D,0};Y[i]={-D,D};vm[i]=13290495;}
    B.s[i]=signs>>i&1?-1:1;
    B.p[3*i]={-vm[i],vm[i]};B.p[3*i+1]=B.p[3*i+2]={0,D};
 }
 B.p[0]={4641015,4641018};B.p[1]={4226496,4226499};B.p[2]={0,0};
 search(B,st,0,86);
 printf("%d %d %lld %lld ",mode,signs,visited,owned);st.print();
 return st.live==0?0:1;
}