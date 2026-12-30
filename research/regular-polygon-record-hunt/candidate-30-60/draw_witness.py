"""Render the two numerical parent placements of the proposed common refinement.
Input is the original rational overlay plus approximate drawing-frame maps: this
is an illustration, not a substitute for the exact witness.
"""
import json,math,sys
from fractions import Fraction as F
from pathlib import Path
from html import escape
from collections import defaultdict
def graph_color(cells):
  edge=defaultdict(list);adj={c['id']:set() for c in cells}
  for c in cells:
    pts=[tuple(z) for z in c['nominalVertices']]
    for a,b in zip(pts,pts[1:]+pts[:1]):edge[tuple(sorted((a,b)))].append(c['id'])
  for vs in edge.values():
    if len(vs)==2:a,b=vs;adj[a].add(b);adj[b].add(a)
  colors={}; use=[0]*8
  while len(colors)<len(cells):
    i=max((a for a in adj if a not in colors),key=lambda a:(len({colors[b] for b in adj[a] if b in colors}),len(adj[a]),-a))
    av=[j for j in range(8) if all(colors.get(b)!=j for b in adj[i])]
    k=min(av,key=lambda k:use[k]);use[k]+=1;colors[i]=k
  return colors
def svg(cells,maps):
  w,h=1200,650
  palette=['#d98977','#f1bc7f','#8fc6bf','#90b4d1','#b0c897','#c5a7c5','#ded494','#9ea8d0']
  col=graph_color(cells)
  v=[f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}">',
     '<title>A 57-piece candidate: regular 30-gon and regular 60-gon</title>',
     '<desc>Schematic matches of the two nominal layouts before proof of exact parent geometry. Matching numbers denote identical pieces.</desc>',
     '<rect width="1200" height="650" fill="#fcfaf5"/>',
     '<g fill="#1f3336" font-family="sans-serif">',
     '<text x="43" y="43" font-size="15" font-weight="bold" letter-spacing="2">REGULAR POLYGON DISSECTION</text>',
     '<text x="43" y="85" font-size="35" font-weight="bold">57 pieces through a common square</text>',
     '<text x="43" y="116" font-size="16">Candidate geometry. The same numbered piece is shown in both arrangements.</text></g>']
  for ni,(n,cx) in enumerate([(30,310),(60,890)]):
    xy={}
    for c in cells:
      a,tx,ty=maps[str(n)][str(c['ALabel' if ni==0 else 'BLabel'])]
      rot=complex(math.cos(a),math.sin(a));tr=complex(tx,ty)
      xy[c['id']]=[rot*complex(float(F(x)),float(F(y)))+tr for x,y in c['nominalVertices']]
    union=sum(xy.values(),[]);L=min(z.real for z in union);R=max(z.real for z in union);U=min(z.imag for z in union);D=max(z.imag for z in union)
    origin=complex((L+R)/2,(U+D)/2);scale=440/max(R-L,D-U)
    def proj(z):return complex(cx,370)+(z-origin)*scale
    for k,zs in xy.items():
      pts=' '.join(f'{proj(z).real:.3f},{proj(z).imag:.3f}' for z in zs)
      v.append(f'<polygon points="{pts}" fill="{palette[col[k]]}" stroke="#223336" stroke-width="0.86" stroke-linejoin="round"><title>Piece {k}</title></polygon>')
    # Place only legible labels; every cell still has an SVG tooltip.
    # Pick deterministic interior point with maximal clearance on a small grid.
    from shapely.geometry import Polygon,Point
    from shapely.ops import polylabel
    for k,zs in xy.items():
      p=Polygon([(proj(z).real,proj(z).imag) for z in zs]);q=polylabel(p,tolerance=.75);rad=q.distance(p.boundary)
      if rad>=4:
        fs=min(13,rad*1.02)
        v.append(f'<text x="{q.x:.2f}" y="{q.y+fs*.32:.2f}" text-anchor="middle" font-family="sans-serif" font-size="{fs:.1f}" font-weight="600" fill="#1a2d30">{k}</text>')
    v.append(f'<text x="{cx}" y="617" text-anchor="middle" font-family="sans-serif" font-size="21" font-weight="bold" fill="#203a3b">Regular {n}-gon</text>')
  v.append('</svg>');return '\n'.join(v)+'\n'
if __name__=='__main__':
  inputs=Path(sys.argv[1]);maps=json.loads(Path(sys.argv[2]).read_text());cells=json.loads(inputs.read_text())['cells'];out=Path(sys.argv[3]);out.write_text(svg(cells,maps))

