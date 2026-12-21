"""Replay with just single and double obstructions, plus a single fork mode."""
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory
from concurrent.futures import ThreadPoolExecutor
import os

HERE = Path(__file__).resolve().parent

def replace_once(s, start, end, body):
    assert s.count(start) == 1 and s.count(end) == 1
    a, b = s.index(start), s.index(end)
    assert a < b
    return s[:a] + body + s[b:]

def compact(s, outer):
    # One return only. There is no recursion. A fork uses at most two options.
    if outer:
        s = replace_once(s, 'bool forced(', 'bool both;', r"""
bool fork2(int tag, V z, const Motion m[]){
    int options=0;
    for(int i=0;i<3;i++){
        V w=tag?m[i].g(z):m[i].f(z);
        I dw=(tag?m[i].ge(z):m[i].fe(z))+pad;
        if((tag?sm(w):hm(w)) < -dw)continue;
        if(++options>2)return false;
        bool found=false;
        for(int j=0;j<3;j++)if(j!=i){
            V x=tag?m[j].f(w):m[j].g(w);
            I dx=dw+(tag?m[j].fe(w):m[j].ge(w))+pad;
            if((tag?hm(x):sm(x))<=dx)continue;
            bool sole=true;
            for(int k=0;k<3;k++)if(k!=j){
                V u=tag?m[k].g(x):m[k].f(x);
                I du=dx+(tag?m[k].ge(x):m[k].fe(x))+pad;
                if((tag?sm(u):hm(u))>=-du)sole=false;
            }
            if(sole){found=true;break;}
        }
        if(!found)return false;
    }
    return true;
}
""")
        # b[1] is the separation in double mode.
        s = replace_once(s, '    if(W<D/22){', '    return true;\n}\nvoid search', r"""    if(both&&B.b[1]==0&&W<D/22){
        for(size_t p=0;p<min(probes.size(),cap);p++){
            if(fork2(probes[p].tag,probes[p].z,m)){st.two++;return false;}
        }
    }
""")
    else:
        s = replace_once(s, 'bool forced(', 'long long visited,owned;', '')
        s = replace_once(s, '    if(W<D/28){', '    return true;\n}\nvoid search', '')
    assert 'blocked(' not in s and 'bool forced(' not in s
    return s

def main():
    with TemporaryDirectory() as td:
        td = Path(td)
        tasks = []
        for name, outer in [('hexagon',True),('interior',False)]:
            src=td/(name+'.cpp')
            exe=td/name
            src.write_text(compact((HERE/('check_'+name+'.cpp')).read_text(),outer))
            run([os.environ.get('CXX','g++'),'-std=c++17','-O3',str(src),'-o',str(exe)],check=True)
            if outer:
                for mode,n in [('double',4),('tangent',8)]:
                    tasks.extend([str(exe),mode,str(k)] for k in range(n))
            else:
                tasks.extend([str(exe),str(s),str(i)] for s,n in enumerate([2,3,2,1]) for i in range(n))
        with ThreadPoolExecutor(max_workers=int(os.environ.get('JOBS',1))) as pool:
            for row in pool.map(check_output,tasks):
                print(row.decode().strip(),flush=True)

if __name__=='__main__':
    main()
