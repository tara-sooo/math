#include "areas.h"

bool components(int omit){
    // pack.py verifies these are precisely the two components on side zero.
    if((tag!="6000"&&tag!="6001")||allowed!=902||omit!=7)return false;
    int keep=allowed^(1<<omit);
    constexpr L r=1000000;
    for(int on_left=keep;;on_left=(on_left-1)&keep){
        bool ruled=false;
        for(int side:{0,1})for(int j=0;j<10&&!ruled;j++)if(allowed>>j&1){
            for(int t=0;t<100&&!ruled;t++){
                V x=center(tile[side][j].sample(t));
                if(!tile[side][j].contains(x,r))continue;
                bool covered=false;
                for(int i=0;i<10;i++)if(keep>>i&1){
                    int part=(on_left>>i&1)?6:896;
                    if(side==0&&!(part>>j&1))continue;
                    V y=g[side][i].image(x);
                    if(!outside(1-side,side?part:allowed,y,r)){covered=true;break;}
                }
                if(!covered)ruled=true;
            }
        }
        if(!ruled)return false;
        if(!on_left)break;
    }
    return true;
}
void run(int omit,int k){
    if(k<10){
        for(int i=0;i<(k==omit||!(allowed>>k&1)?1:int(maps[k].size()));i++){
            pick[k]=i;
            g[0][k]=maps[k][i].f;g[1][k]=maps[k][i].b;
            run(omit,k+1);
        }
        return;
    }
    tested++;
    for(int j=0;j<trials;j++)for(int s:{0,1})if(witness(s,omit,j)){blocked++;return;}
    if(components(omit)){component++;return;}
    cout<<tag<<" "<<allowed<<" "<<omit<<" ";
    for(int t:pick)cout<<t;
    cout<<endl;
}
int main(int argc,char**argv){
    int n=5;
    if(argc>1)n=stoi(argv[1]);
    if(argc>2)trials=stoi(argv[2]);
    if(argc>3)limit=stoi(argv[3]);
    assert(1<=n&&n<=10&&limit>=1&&limit<=1024&&trials>=1&&trials<=100000);
    for(auto &p:parent)p.read();
    int count=0;
    while(cin>>tag){
        count++;
        for(int i=0;i<10;i++){
            tile[0][i].read();tile[1][i].read();
            int c;cin>>c;assert(c>=1);
            maps[i].resize(c);
            for(auto &pair:maps[i]){pair.f.read();pair.b.read();}
        }
        for(allowed=0;allowed<1024;allowed++)if(__builtin_popcount(allowed)==n)
            for(int i=0;i<10;i++)if(allowed>>i&1)run(i,0);
    }
    assert(count==28&&cin.eof());
    cerr<<"tested "<<tested<<" area "<<blocked<<" single "<<one<<" max balls "<<worst
        <<" components "<<component<<" unresolved "<<tested-blocked-component<<endl;
    return tested==blocked+component?0:1;
}
