"""Render the two contact/strip examples. This floating point illustration
is separate from the rational proof in count.py. No third-party packages.
"""
from math import cos, sin, pi, sqrt
import count as g


def val(x):
    return (x.lo+x.hi)/(2*g.SCALE)


d,s,k,h = map(val,(g.D,g.S,g.K,g.Y))
D = [complex(cos((2*j-7)*pi/12),sin((2*j-7)*pi/12)) for j in range(12)]
H = d*complex(sqrt(3)/2,0.5)
targets = [D[5:9], [D[4],D[5],H], D[:5]+[H], [D[5],*D[8:],D[0]]]
mid = (k+s/2)/2
tip = complex(mid,-h-s*sin(pi/5))
S = [complex(val(x),val(y)) for x,y in g.BASE]
S.insert(1,tip)


def area(t):
    return sum((a.conjugate()*b).imag for a,b in zip(t,t[1:]+t[:1]))/2


def clip(poly, window):
    if area(window)<0:
        window = window[::-1]
    for a,b in zip(window,window[1:]+window[:1]):
        out = []
        if not poly:
            return []
        u = poly[-1]
        for v in poly:
            x,y = ((b-a).conjugate()*(u-a)).imag, ((b-a).conjugate()*(v-a)).imag
            if x*y < 0:
                out.append(u+(v-u)*x/(x-y))
            if y >= 0:
                out.append(v)
            u = v
        poly = out
    out = [v for u,v in zip(poly[-1:]+poly[:-1],poly) if abs(v-u)>1e-9]
    return out if len(out)>=3 else []


def align(p,q):
    for j,b in enumerate(q):
        for step in [1,-1]:
            for rev in [False,True]:
                conj = complex.conjugate if rev else lambda z:z
                r = (q[(j+step)%len(q)]-b)/conj(p[1]-p[0])
                def fit(z,b=b,r=r,conj=conj,a=p[0]):
                    return b+r*conj(z-a)
                if abs(abs(r)-1)<1e-9 and all(
                        abs(fit(z)-q[(j+step*n)%len(q)])<1e-9 for n,z in enumerate(p)):
                    return fit
    raise ValueError("congruence failure")


def diagram(row_number):
    period,rows = next(g.all_strips())
    row = rows[row_number]
    p,w,l,c = map(val,g.frame(period,-1))
    tau = val(g.tangency(period,row,6)[0]) if row_number == 6 else 0.8
    def swap(z):
        return complex(c,l)*z.conjugate()
    links = {}
    for t in row:
        poly = [complex(val(g.measured(x)),val(g.measured(y))) for x,y in t.points]
        links[t.label] = poly,align(poly,targets[t.label])
    cells = []
    for (name,sign,j),vertices in g.red_tiles():
        red = [complex(val(x),val(y)) for x,y in vertices]
        for label,(blue,fit) in sorted(links.items()):
            for m in range(-8,9):
                delta = (m+tau)*p
                z = clip(red,[swap(v+delta) for v in blue])
                if abs(area(z)) < 1e-10:
                    continue
                a = [sign*(v-2*k*j) for v in z]
                if name == 'C':
                    a = [complex(mid,-h)+complex(cos(pi/5),-sin(pi/5))*v for v in a]
                b = [fit(swap(v)-delta) for v in z]
                cells.append(((name,sign,j,label,m),a,b,z))
    cells.sort(key=lambda x:(x[0][0],x[0][1]*(1 if x[0][0]=='B' else -1),x[0][3:]))
    assert len(cells) == 10
    for j,parent in [(1,S),(2,D)]:
        assert abs(sum(abs(area(t[j])) for t in cells)-3)<1e-8
        for i,t in enumerate(cells):
            assert abs(abs(area(t[j]))-abs(area(t[3])))<1e-8
            assert abs(abs(area(clip(t[j],parent)))-abs(area(t[j])))<1e-8
            assert all(abs(area(clip(t[j],u[j])))<1e-8 for u in cells[:i])
    return cells,tau


palette = ['#f98670','#efc461','#55c3a0','#88bde6','#d992c1',
           '#8a9fd8','#b1d9ca','#f2a862','#cccaef','#63c3cf']
ink = '#183048'


def render():
    out = ['<svg xmlns="http://www.w3.org/2000/svg" width="1440" height="1050" viewBox="0 0 1440 1050">',
           '<title>Two ten-piece pentagon and dodecagon dissections</title>',
           '<rect width="1440" height="1050" fill="#f8fafc"/>',
           '<g font-family="DejaVu Sans, sans-serif" fill="#183048">']
    def put(x,y,text,size,bold=0,anchor="start"):
        out.append(f'<text x="{x}" y="{y}" text-anchor="{anchor}" font-size="{size}" '
                   f'font-weight="{700 if bold else 400}">{text}</text>')
    put(45,52,'Pentagon  /  Dodecagon',32,1)
    put(1390,50,'PT     •     10 cells in each row',20,0,'end')
    for i,(x,title) in enumerate([(245,'Pentagon'),(720,'Common region'),(1195,'Dodecagon')]):
        put(x,104,title,21,1,'middle')
    for r,number in enumerate([7,6]):
        cells,tau = diagram(number)
        cy = 328+445*r
        for i,(x,scale,col) in enumerate([(245,172,1),(720,134,3),(1195,172,2)]):
            pts = [z for cell in cells for z in cell[col]]
            center = complex((max(z.real for z in pts)+min(z.real for z in pts))/2,
                             (max(z.imag for z in pts)+min(z.imag for z in pts))/2)
            labels = []
            for j,cell in enumerate(cells):
                poly = [(z-center)*scale+complex(x,cy) for z in cell[col]]
                path = ' '.join(f'{v.real:.5f},{v.imag:.5f}' for v in poly+[poly[0]])
                out.append(f'<polygon fill="{palette[j]}" stroke="{ink}" '
                           f'stroke-width="1.5" stroke-linejoin="round" points="{path}"/>')
                a = sum(poly)/len(poly)
                labels.append((a,j))
            for a,j in labels:
                offset = {
                    (0,0,0):39+17j,(0,1,0):41-46j,(0,2,0):-43-22j,
                    (1,0,0):34+12j,(1,1,0):39-40j,(1,2,0):28+8j,
                    (1,0,4):4+37j,(1,1,4):0+39j,(1,2,4):12-35j,
                    (1,0,5):-58-36j,(1,1,5):5-42j,(1,2,5):-44+6j,
                    (1,0,7):47-14j,(1,1,7):-35-14j,(1,2,7):11+50j
                }.get((r,i,j),0)
                v = a+offset
                if offset:
                    out.append(f'<path d="M{a.real:.2f},{a.imag:.2f} L{v.real:.2f},{v.imag:.2f}" '
                               f'stroke="{ink}" stroke-width="1.2"/>')
                    out.append(f'<circle cx="{a.real:.2f}" cy="{a.imag:.2f}" r="2.6" fill="{ink}"/>')
                out.append(f'<circle cx="{v.real:.2f}" cy="{v.imag:.2f}" r="12.2" fill="white" fill-opacity=".92"/>')
                put(round(v.real,2),round(v.imag+5.1,2),chr(65+j),14,1,'middle')
        put(720,cy+164,'Row 7   /   phase 4/5' if r==0 else
            'Row 6   /   isolated phase ≈ 0.5704961168',18,1,'middle')
    out.append('<path d="M45 548 H1395" stroke="#ccd6df"/>')
    put(720,1020,'Letters identify congruent pieces within each row.  The pentagon and dodecagon are drawn to the same scale.',16,0,'middle')
    out.append('</g></svg>')
    return '\n'.join(out)+'\n'


if __name__ == '__main__':
    from pathlib import Path
    Path(__file__).with_name("pt.svg").write_text(render(),encoding="utf-8")
