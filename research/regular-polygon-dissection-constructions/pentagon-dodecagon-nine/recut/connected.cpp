#include "rotation.h"
#include "flags.h"

int main() {
    init();
    string key;
    int m,n,all=0,unresolved=0;
    while(cin>>key>>m>>n) {
        assert(m==1&&n==1);
        auto a=read_shape(),b=read_shape();
        all++;
        bool r=rotations(a,b);
        bool g=folded(a,b,key);
        if(!r||!g) {
            unresolved++;
            cout<<key<<" excluded by rotation test "<<r<<" by axis test "<<g<<endl;
        }
    }
    assert(cin.eof());
    cerr<<"connected "<<all<<" frames "<<frames<<" undecided frames "<<rot_uncertain
        <<" unresolved records "<<unresolved<<endl;
    return unresolved?1:0;
}
