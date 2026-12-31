
from math import *
from itertools import accumulate
from ctypes import *
import numpy as np
lib=CDLL("libgeos_c.so.1")
def geos(name,typ,*args):
    f=getattr(lib,name)
    f.argtypes=args
    f.restype=typ
    return f
P=c_void_p
D=c_double
I=c_int
geos("initGEOS",None,P,P)(None,None)
reader=geos("GEOSWKTReader_create",P)()
read=geos("GEOSWKTReader_read",P,P,c_char_p)
valid=geos("GEOSisValid",c_byte,P)
destroy=geos("GEOSGeom_destroy",None,P)
getarea=geos("GEOSArea",I,P,POINTER(D))
def poly(coords):
    z=[]
    for p in coords:
        if not z or abs(z[-1]-p)>1e-11:z.append(p)
    if abs(z[-1]-z[0])<1e-11:z.pop()
    if globals().get("sink") is not None:sink.append(z)
    wkt="POLYGON (("+",".join("%.17g %.17g"%(p.real,p.imag) for p in z+[z[0]])+"))"
    r=read(reader,wkt.encode())
    assert valid(r),wkt[:1000]
    a=D()
    assert getarea(r,byref(a))
    destroy(r)
    return a.value
def split(s):

    # s=3,5,7 -> 1,1,3 ; s=9,11,13->3,3,5
    p=2*((s-1)//6)+1
    return p,s-2*p,p
def chain(z):
    return list(accumulate(z,initial=0j))
def between(u,v):
    l,r=chain(u),chain(v)
    assert abs(l[-1]-r[-1])<2e-9
    return l+r[-2:0:-1]
def close(a,b,eps=2e-8):
    assert abs(a-b)<=eps*max(abs(a),abs(b),1e-10),(a,b)
def lens(s,n):
    a=pi/n
    return s*sin(2*a)-sin(s*2*a)
def group(s,n,t,check_union=True):
    p,q,_=split(s)
    step=2*sin(pi/n)
    dirs=[step*complex(cos(i*pi/n),sin(i*pi/n)) for i in range(-s+1,s,2)]
    A=dirs[:p][::-1];B=dirs[p:p+q][::-1];C=dirs[p+q:][::-1]
    a,b,h=sum(A).real,sum(B).real,-sum(A).imag
    l=a+b
    H=2*h*t
    g=max(z.imag for z in chain(B))
    assert g<h
    assert 2*a+b<1/3 and H<.2
    global sink
    sink=None
    k=between(A+B+C,C+B+A)
    area=poly(k)
    close(area,2*h*l)
    close(lens(s,n),2*h*l+2*lens(p,n)+lens(q,n),.00001)
    # normalized gap heights and exact stack contours; a tooth every 1/t
    A=[z.real+1j*z.imag/H for z in A]
    B=[z.real+1j*z.imag/H for z in B]
    C=[z.real+1j*z.imag/H for z in C]
    e=(1-2*a-b)/2
    back=[-z for z in A[::-1]]
    left=[e+a+z for z in chain((back+C)*t)]
    right=[e+l+z for z in chain((C+back)*t)]
    btm=[0]+[e+a+z for z in chain(B)]+[1]
    top=[z+1j for z in btm]
    tiles=[ [e+1j*((idx+.5)/t)+z for z in between(A+B+C,C+B+A)] for idx in range(t)]
    sink=[]
    leftarea=poly([0]+left+[1j])
    rightarea=poly([1]+right+[1+1j])
    close(leftarea+rightarea,1-l)
    lowarea=poly([-2j,1-2j]+btm[::-1])
    higharea=poly([3j,1+3j]+top[::-1])
    close(lowarea+higharea,4)
    close(lowarea+higharea+leftarea+rightarea+t*area/H,5)
    for j,z in enumerate(right):
        zz=left[(j+p)%(2*p*t)]
        assert abs(zz.real+l-z.real)<1e-9
        assert abs(zz.imag-((j+p)//(2*p*t)*-1 + z.imag + .5/t))<1e-9
    assert 1/3 < min(z.real for z in left) and max(z.real for z in left)<2/3
    assert all(1/3 < z.real < 2/3 for z in btm[1:-1])
    # compare stack w/union of strips at generic x by interpolation
    for y in [.001,.029,.405,.996, .513]:
        x1=np.interp(y,[z.imag for z in left],[z.real for z in left])
        x2=np.interp(y,[z.imag for z in right],[z.real for z in right])
        assert e-1e-9<=x1<=e+a+1e-9 and e+l-1e-9<=x2<=1-e+1e-9
    if not check_union:
        return area
    for run in tiles:
        poly(run)
    strs=[",".join("%.14g %.14g"%(z.real,z.imag) for z in r+[r[0]]) for r in sink]
    inp="GEOMETRYCOLLECTION ("+",".join("POLYGON (("+r+"))" for r in strs)+")"
    src=read(reader,inp.encode())
    out=union(src)
    assert out and valid(out)
    w=D()
    getarea(out,byref(w))
    close(w.value,5,1e-10)
    destroy(src);destroy(out)
    sink=None
    return area
union=geos("GEOSUnaryUnion",P,P)
for s in range(3,300,2):
    for t in (1,2,7,31):
        group(s,max(10000,80*s),t,check_union=False)
print("passed: 596 group checks")
for s in (3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,33,35,37,39,41,43,81,109,333):
    for t in (1,2,3,7,19):
        group(s,max(5400,60*s),t)
print("passed: 120 stack and fill layout unions")

geos("GEOSWKTReader_destroy",None,P)(reader)
geos("finishGEOS",None)()
