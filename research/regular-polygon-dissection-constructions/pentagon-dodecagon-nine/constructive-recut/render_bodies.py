"""Draw the exact verified rings; all rounding is for this SVG only."""
from pathlib import Path
def render(s,t,g,polys,ar,tot,fn):
 from h_identity39 import poly
 color={'B':'#237b8d','C':'#edab4e','F':'#8173b1','I':'#ba5a70','J':'#52a283'}
 def xy(v):return (float(v[0]),float(v[1]))
 images=(polys,{k:poly(g[k],v)for k,v in polys.items()})
 L=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1200 640" role="img" aria-labelledby="title desc"><title id="title">Five Jordan polygons connecting all old H corners to the native piece bodies</title><desc id="desc">The same five colored simple polygons are shown in the pentagon and dodecagon. Four fixed gray pieces are preserved. Unfilled yellow areas remain.</desc><defs><pattern id="vac" width="7" height="7" patternUnits="userSpaceOnUse" patternTransform="rotate(32)"><rect width="7" height="7" fill="#fff8dc"/><path d="M0 0V7" stroke="#e5c98c" stroke-width="1.3"/></pattern></defs><rect width="1200" height="640" fill="#fbfcf7"/><g font-family="DejaVu Sans,sans-serif" fill="#172c33">','<text x="38" y="51" font-size="33" font-weight="700">Five Jordan pieces reach all four corners</text>',f'<text x="40" y="83" font-size="17">Pentagon ↔ dodecagon · phase 39/50 · {100*float(ar/tot):.3f}% of the movable region covered · partial construction only</text>','<path d="M40 103H1160" stroke="#b6c2bc"/>']
 for side,(old,new) in enumerate(zip((s,t),images)):
  pts=[xy(w)for q in old.values()for w in q];xs=[a for a,b in pts];ys=[b for a,b in pts];mx=(min(xs)+max(xs))/2;my=(min(ys)+max(ys))/2;fac=min(468/(max(xs)-min(xs)),374/(max(ys)-min(ys)));cx=302+596*side;cy=322
  def pj(z):
   x,y=xy(z);return cx+fac*(x-mx),cy-fac*(y-my)
  def coords(p):return ' '.join('%.4f,%.4f'%pj(z)for z in p)
  L.append(f'<text x="{cx}" y="133" text-anchor="middle" font-size="16" font-weight="700">'+('SOURCE · REGULAR PENTAGON' if not side else 'TARGET · REGULAR DODECAGON')+'</text>')
  for k,p in old.items():
   ink='#cdd4d4' if k in 'ADEG' else 'url(#vac)';L.append(f'<polygon points="{coords(p)}" fill="{ink}" stroke="#767f80" stroke-opacity=".37" stroke-width=".7" />')
  for k,p in new.items():
   L.append(f'<polygon points="{coords(p)}" fill="{color[k]}" stroke="#203d44" stroke-width=".68" stroke-linejoin="round"><title>{k}: verified Jordan polygon</title></polygon>')
  L.append(f'<polygon points="{coords(old["H"])}" fill="none" stroke="#69431b" stroke-width="1.7" stroke-dasharray="5 3" />')
  for z in old['H']:
   x,y=pj(z);L.append(f'<circle cx="{x:.3f}" cy="{y:.3f}" r="3.1" fill="#fffbf5" stroke="#69431b" stroke-width="1.3"/>')
 L.append('<path d="M40 528H1160" stroke="#b6c2bc"/>')
 x=46
 for k,v in color.items():
  L.append(f'<rect x="{x}" y="549" width="21" height="16" rx="3" fill="{v}"/><text x="{x+28}" y="563" font-size="15" font-weight="700">{k}</text>');x+=65
 L.append('<rect x="415" y="549" width="24" height="16" fill="#cdd4d4"/><text x="449" y="562" font-size="14">4 fixed pieces</text><rect x="601" y="549" width="24" height="16" fill="url(#vac)" stroke="#d6bd7d"/><text x="635" y="562" font-size="14">unfilled</text><path d="M756 557h32" stroke="#69431b" stroke-width="1.7" stroke-dasharray="5 3"/><text x="799" y="562" font-size="14">old H boundary and corners</text>')
 L.append('<text x="45" y="604" font-size="14" fill="#4d6064">All five bodies are simple disks on both sides. All eight corner wedges have positive width; some verified connectors are too narrow to see at this scale.</text></g></svg>')
 Path(fn).write_text('\n'.join(L)+'\n')
