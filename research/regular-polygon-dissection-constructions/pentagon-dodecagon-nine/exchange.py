"""One exact geometric exchange, rendered numerically using draw.py."""
from pathlib import Path
from draw import D, H, S, d, area, clip, align, diagram, palette, ink


def exchange():
    cells,_ = diagram(6)
    a,b = [[t[i][:] for t in cells] for i in (1,2)]
    x,y,z = a[2]
    lam = abs(a[4][0]-a[4][1])/d
    assert 0 < lam < 1
    u,v = x+lam*(z-x),H+lam*(D[5]-H)
    a[3][5] = a[4][1]
    b[3][5] = v
    a[4] = [x,u,y]
    a[2],b[2] = [u,y,z],[v,D[4],D[5]]
    for s,t in zip(a,b):
        align(s,t)
    for parent,parts in [(S,a),(D,b)]:
        assert abs(sum(abs(area(p)) for p in parts)-3)<1e-8
        for i,p in enumerate(parts):
            assert abs(abs(area(p))-abs(area(clip(p,parent))))<1e-8
            assert all(abs(area(clip(p,q)))<1e-8 for q in parts[:i])
    return a,b


def render():
    a,b = exchange()
    out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1130 650" width="1130" height="650">',
           '<title>Transfer of triangle E in the row 6 construction</title>',
           '<rect width="1130" height="650" fill="#f8fafc"/>',
           '<g font-family="DejaVu Sans, sans-serif" fill="#183048">',
           '<text x="40" y="47" font-size="25" font-weight="700">Row 6   /   Transferring triangle E</text>',
           '<text x="1080" y="47" font-size="20" text-anchor="end">10 pieces</text>']
    palette2 = palette[:]
    palette2[4] = '#eb2774'
    for j,t in enumerate((a,b)):
        z = [v for p in t for v in p]
        mid = complex((max(v.real for v in z)+min(v.real for v in z))/2,
                      (max(v.imag for v in z)+min(v.imag for v in z))/2)
        def project(v):
            return 220*(v-mid)+complex(283+562*j,332)
        for i,p in enumerate(t):
            path = ' '.join(f'{project(v).real:.4f},{project(v).imag:.4f}' for v in p+[p[0]])
            out.append(f'<polygon points="{path}" fill="{palette2[i]}" stroke="{ink}" '
                       'stroke-linejoin="round" stroke-width="1.7"/>')
        # Mark the now internal old D/E or D/C boundary with a dashed line.
        cells,_ = diagram(6)
        r,s = map(project,cells[3][j+1][5:7])
        out.append(f'<line x1="{r.real:.3f}" y1="{r.imag:.3f}" x2="{s.real:.3f}" '
                   f'y2="{s.imag:.3f}" stroke="{ink}" stroke-dasharray="5 4" stroke-width="1.2"/>')
        for i,p in enumerate(t):
            v = project(sum(p)/len(p))
            offset = [{0:45+19j,4:16-30j,5:-65-44j,7:50-18j},
                      {0:33-8j,4:-16-35j,5:-47-3j,7:22+55j}][j].get(i,0j)
            w = v+offset
            if offset:
                out.append(f'<line x1="{v.real:.3f}" y1="{v.imag:.3f}" x2="{w.real:.3f}" '
                           f'y2="{w.imag:.3f}" stroke="{ink}" stroke-width="1.5"/>')
                out.append(f'<circle cx="{v.real:.3f}" cy="{v.imag:.3f}" r="2.8" fill="{ink}"/>')
            bg,fg = ('#eb2774','white') if i==4 else ('white',ink)
            out.append(f'<circle cx="{w.real:.3f}" cy="{w.imag:.3f}" r="13.8" fill="{bg}"/>')
            out.append(f'<text x="{w.real:.3f}" y="{w.imag+6:.3f}" text-anchor="middle" '
                       f'font-weight="700" font-size="16" fill="{fg}">{chr(65+i)}</text>')
    out.append('<text x="565" y="618" font-size="18" text-anchor="middle">'
               'Dashed lines mark removed seams.  Piece D gains the same area on both sides.</text>')
    out.append('</g></svg>')
    return '\n'.join(out)+'\n'


if __name__ == '__main__':
    Path(__file__).with_name('exchange.svg').write_text(render(),encoding='utf-8')
