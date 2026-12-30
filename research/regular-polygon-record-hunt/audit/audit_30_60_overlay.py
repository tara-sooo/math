"""Independent crossed-edge certificate, not a proof that two published layouts are exact.

Run: python3 audit_30_60_overlay.py PATH/4-30.svg PATH/4-60.svg
Original schematic downloads: https://www.gavin-theobald.uk/HTML/Images/4-30.svg
and https://www.gavin-theobald.uk/HTML/Images/4-60.svg. Both square sides
are 21260 coordinate units. No tolerance is used as equality, and no
floating-point clipping or pixel-derived areas are used in this audit.
"""
import hashlib
import re
import sys
import xml.etree.ElementTree as ET
from pathlib import Path

DIGEST = {
    30: '2a7da9a01496796356cd568eb56547d30bad9d980104ec1dbdd2c2d88aa4f2a6',
    60: '417200415f7ea63418880112c28aa3b9edf45fca3a0c0b99833212f6775ae4aa',
}
CORNERS = {(1707,5553), (22967,5553), (22967,26813), (1707,26813)}
def cuts(path, n):
    f = Path(path)
    assert hashlib.sha256(f.read_bytes()).hexdigest() == DIGEST[n]
    res, frames = [], 0
    for el in ET.parse(f).getroot():
        if el.get('fill') or el.get('stroke'):
            continue   # output paths inherit the stroke; fill-only visual effects are not edges
        d = el.attrib['d']
        assert not set(re.findall(r'[a-zA-Z]', d)) - set('MLHVZ')
        pt = None
        for m in re.finditer(r'([MLHVZ])([^MLHVZ]*)', d):
            op = m[1]
            v = list(map(int, m[2].split()))
            if op == 'M':
                assert len(v) == 2
                start = pt = tuple(v)
                continue
            assert pt is not None
            if op == 'L':
                assert len(v) == 2
                q = tuple(v)
            elif op == 'H':
                assert len(v) == 1
                q = (v[0], pt[1])
            elif op == 'V':
                assert len(v) == 1
                q = (pt[0], v[0])
            else:
                assert not v
                q = start
            if max(q[0], pt[0]) <= 23000:
                assert min(q[0],pt[0]) >= 1707 and max(q[0],pt[0]) <= 22967
                assert min(q[1],pt[1]) >= 5553 and max(q[1],pt[1]) <= 26813
                if q != pt:
                    if q in CORNERS and pt in CORNERS and (q[0]==pt[0] or q[1]==pt[1]):
                        frames += 1
                    else:
                        res.append((pt,q))
            else:
                assert min(q[0],pt[0]) > 23000
            pt = q
    assert frames == 4
    assert len({tuple(sorted(e)) for e in res}) == len(res)
    return res

def orient(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])
def l1(a,b):
    return abs(a[0]-b[0])+abs(a[1]-b[1])
def certified_orientation(a,b,c,eps):
    # For every original vertex independently perturbed coordinatewise by
    # at most eps, the changed difference vectors have l-infinity <=2eps.
    # Bilinearity bounds the change of their cross product by the following.
    D = orient(a,b,c)
    err = 2*eps*(l1(a,b)+l1(a,c)) + 8*eps**2
    return (1 if D>err else -1 if D < -err else 0)
def classify(e,f,eps):
    a,b=e
    c,d=f
    if any(min(a[k],b[k]) > max(c[k],d[k])+2*eps or
           min(c[k],d[k]) > max(a[k],b[k])+2*eps for k in (0,1)):
        return 'disjoint'
    s,t,u,v = [certified_orientation(*q,eps) for q in
               [(a,b,c),(a,b,d),(c,d,a),(c,d,b)]]
    if s*t>0 or u*v>0:
        return 'disjoint'
    if s*t<0 and u*v<0:
        return 'cross'
    return 'unresolved'
def run(f30,f60):
    A,B = cuts(f30,30),cuts(f60,60)
    assert (len(A),len(B)) == (64,153)
    pairs = []
    for i,e in enumerate(A):
        for j,f in enumerate(B):
            z=classify(e,f,8)
            assert z!='unresolved',(i,j)
            if z=='cross':
                pairs.append((i,j))
    assert len(pairs)==22
    print('64 x 153 = 9792 seam pairs; 22 strict crossings, 9770 separated, 0 unresolved')
    print('Every sign/classification is stable under independent endpoint-coordinate changes <= 8.')
    print('IF both exact square diagrams realize their 13 and 23 pieces within those bounds,')
    print('overlay faces = 13 + 23 - 1 + 22 = 57.')
    print('crossing pairs (zero-based stroke order):',pairs)
if __name__=='__main__':
    run(*sys.argv[1:])
