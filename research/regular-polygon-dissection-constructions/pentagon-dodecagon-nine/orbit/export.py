"""Export all pending instances and draw one pair of original ten-cell layouts."""
from poses import *
from boundaries import arrangement, boundary
import json

def point(z):
    return [float(x) for x in z]
def polygon(p):
    return [point(z) for z in p]
def pose(m):
    o,(x,y),s=m
    return dict(offset=point(o),matrix=[point((x,-s*y)),point((y,s*x))])
def perimeter(ps,group):
    n,segs=boundary(*arrangement(ps),group)
    out=dict(segs)
    p=segs[0][0]
    seq=[]
    while p in out:
        seq.append(p)
        p=out.pop(p)
    assert n==1 and not out and len(seq)==len(segs) and p==seq[0]
    return seq

fixed=[0,3,4,6]
rework=[1,2,5,7,8,9]
motions=[1,2,5,8,9]
letter='ABCDEFGHIJ'
def render(aa,bb):
    # Screen coordinates have positive y downwards.
    out=['<svg xmlns="http://www.w3.org/2000/svg" width="1340" height="815" viewBox="0 0 1340 815">',
         '<title>正五角形と正十二角形の9ピース探索　元の10枚と切り直す領域</title>',
         '<rect width="1340" height="815" fill="#f9faf8"/>',
         '<g font-family="Noto Sans CJK JP, sans-serif" fill="#142d40">']
    def label(x,y,s,size=20,color="#142d40",weight=500,anchor="middle"):
        out.append(f'<text x="{x:.1f}" y="{y:.1f}" font-size="{size}" text-anchor="{anchor}" font-weight="{weight}" fill="{color}">{s}</text>')
    label(54,50,"正五角形と正十二角形の9ピース探索",32,weight=700,anchor="start")
    label(54,91,"元の10枚のうち4枚を固定し、残る6枚分の領域を5枚で埋める問題です。",21,anchor="start")
    label(1286,50,"配置 7101",21,color="#375869",weight=600,anchor="end")
    label(1286,91,"位相  3/4",19,color="#375869",anchor="end")
    out.append('<path d="M54 118H1286" stroke="#bfcbd0" stroke-width="1.5"/>')
    colors={0:'#5885a2',3:'#395c79',4:'#315269',6:'#426f89'}
    for ii,(ps,parent,x0,y0) in enumerate([(aa,pent,350,407),(bb,D,987,407)]):
        scale=228
        cx,cy=(float(MID),-.38808) if not ii else (0,0)
        def coords(z):
            a,b=point(z)
            return x0+(a-cx)*scale,y0-(b-cy)*scale
        def draw(p,fill,stroke,width,pattern=''):
            t=' '.join('%.4f,%.4f'%coords(z) for z in p)
            out.append(f'<polygon points="{t}" fill="{fill}" stroke="{stroke}" stroke-linejoin="round" stroke-width="{width}" {pattern}/>')
        draw(parent,'#c9eee2','none',0)
        for j in rework:draw(ps[j],'#ffbf78' if j==7 else 'none','#477c79',1.45,'stroke-dasharray="6 5"')
        for j in fixed:draw(ps[j],colors[j],'#17354c',1.7)
        draw(perimeter(ps,rework),'none','#167b68',3.2)
        draw(parent,'none','#152d40',2.35)
        for j,p in enumerate(ps):
            x,y=map(lambda w:sum(w)/len(w),zip(*(coords(z) for z in p)))
            if j==0:
                ex,ey=(561,180) if ii==0 else (828,642)
                out.append(f'<path d="M{x:.2f} {y:.2f} L{ex} {ey}" fill="none" stroke="#122f42" stroke-width="1.6"/><circle cx="{x}" cy="{y}" r="3.2" fill="#f9faf8" stroke="#122f42"/>')
                label(ex+(15 if not ii else -14),ey+7,'A',22,weight=700)
            else:
                # B is a trapezoid, D and F are fairly narrow.
                label(x,y+7,letter[j],22,'white' if j in fixed else ('#763500' if j==7 else '#134c43'),700)
    out.append('<path d="M54 674H1286" stroke="#bfcbd0" stroke-width="1.5"/>')
    for x,c,s in [(54,'#395c79','固定する4枚'),(324,'#c9eee2','切り直す領域'),(603,'#ffbf78','Hも切り直しに含め、元の移動は使わない')]:
        out.append(f'<rect x="{x}" y="705" width="24" height="24" fill="{c}" rx="3"/>')
        label(x+36,725,s,20,anchor='start')
    label(54,778,'破線は元の切れ目、緑の実線は切り直す領域の外周です。9枚解は未確認です。',19,'#41616e',anchor='start')
    out.append('</g></svg>')
    Path('residual.svg').write_text('\n'.join(out)+'\n')

def export():
    pending=Path('pending.txt').read_text().splitlines()
    result=[];originals={}
    for tag,u,v,mm in instances():
        if tag=='7101':render(u,v)
        for line in pending:
            name,mask,omit,code=line.split()
            if tag!=name:continue
            assert mask=='934' and omit=='7'
            row,j,back,flip=map(int,tag)
            sol=dict(layout=tag,selector=code,row=row,phase=float(phase(row,CASES[row][j])),
                     dodecagon_reflection=bool(back),pentagon_cap_reflection=bool(flip))
            sol['source'] = polygon(perimeter(u,rework))
            sol['target'] = polygon(perimeter(v,rework))
            sol['motions'] = {letter[i]:pose(mm[i][int(code[i])]) for i in motions}
            originals[tag] = {letter[i]:dict(source=polygon(u[i]),target=polygon(v[i])) for i in range(10)}
            result.append(sol)
    assert len(result)==len(pending)
    Path('pending.json').write_text(json.dumps(dict(status="unresolved",source_parent="regular pentagon",
        target_parent="regular dodecagon",area=3,coordinates="rounded, Cartesian, column vectors, target = matrix * source + offset",
        fixed="ADEG",region="BCFHIJ",permitted_motions="BCFIJ",cases=result,original_layouts=originals),separators=(',',':'))+'\n')

if __name__=='__main__':export()
