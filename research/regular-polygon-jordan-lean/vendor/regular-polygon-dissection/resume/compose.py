#!/usr/bin/env python3
"""Create a same-kernel source port in bounded, deterministic source bundles.
Unlike the diagnostic generator, never redefine the canonical ProblemStatement.
4.32 proofs, including final axiom output, must still be checked by Lean.
No assumptions or proof substitutions introduced by this program.
"""
from pathlib import Path as P
import argparse,re,sys,hashlib,json,collections
D=P(__file__).resolve().parent;port=D.parent;u=port.parent
ap=argparse.ArgumentParser();ap.add_argument('--source',type=P,default=u/'src');ap.add_argument('--overlay',type=P,default=port/'patch');ap.add_argument('--out',type=P,default=port/'chunks');ap.add_argument('--lines',type=int,default=4250);ap.add_argument('--root',default='PolygonDissection.Research.InteriorDissection');opt=ap.parse_args();src=opt.source.resolve();over=opt.overlay.resolve();out=opt.out.resolve();out.mkdir(exist_ok=True,parents=True);moduleDir=out/'PortedPolygonal';moduleDir.mkdir(exist_ok=True)
pin='757b4a18eea87584707afe09edc34cd3d36325cd'
def save_if_changed(p,s):
 data=s.encode();
 if p.is_file() and p.read_bytes()==data:return
 tmp=p.with_suffix(p.suffix+'.tmp');tmp.write_bytes(data);tmp.replace(p)

assert not (out==src or out.is_relative_to(src))
imp=re.compile(r'^\s*(?:public\s+)?import\s+([\w.]+)\s*$',re.M)
canon='PolygonDissection.ProblemStatement';extern={canon,'PolygonDissection.Research.RowGraph.OrbitSign'};text={};height={};deps={};external={};source={};sizes={}
def read(m):
 if m in height:return height[m]
 f=P(*m.split('.')).with_suffix('.lean');p=over/f if (over/f).is_file() else src/f;s=p.read_text();text[m]=s;source[m]=f;sizes[m]=len(s.splitlines());ims=imp.findall(s);deps[m]={i for i in ims if i.startswith('PolygonDissection.')};external[m]=set(ims)-deps[m];height[m]=max((1+read(i) for i in sorted(deps[m])),default=0);return height[m]
read(opt.root);assert canon in height
order=sorted((m for m in height if m not in extern),key=lambda m:(height[m],m));batches=[];group=[];n=0
for m in order:
 if group and n+sizes[m]>opt.lines:batches.append(group);group=[];n=0
 group.append(m);n+=sizes[m]
if group:batches.append(group)
partition = D/'partition.json'
if partition.is_file():
 frozen=json.loads(partition.read_text());all_frozen={m for g in frozen for m in g};assert set(order)<=all_frozen, 'incomplete source partition';batches=[[m for m in group if m not in extern] for group in frozen];assert all(batches)
by={m:i for i,g in enumerate(batches) for m in g}
def getname(i):return 'PortedPolygonal.Chunk%03d'%i
def strip_comments(s):
 out=[];n=0;quoted=False;j=0
 while j<len(s):
  if s[j]=='\n':out.append('\n');j+=1;continue
  if not quoted and s[j:j+2]=='/-':n+=1;j+=2;continue
  if n:
   if s[j:j+2]=='-/':n-=1;j+=2;continue
   j+=1;continue
  if not quoted and s[j:j+2]=='--':
   k=s.find('\n',j);j=len(s) if k<0 else k;continue
  if s[j]=='"':quoted=not quoted;out.append(' ');j+=1;continue
  if quoted and s[j]=='\\':j+=2;continue
  out.append(' ' if quoted else s[j]);j+=1
 return ''.join(out)
def stack(s):
 z=[]
 for l in strip_comments(s).splitlines():
  a=re.fullmatch(r'\s*(?:noncomputable\s+)?section(?:\s+(\S+))?\s*',l)
  if a:z.append(a[1] or '');continue
  a=re.fullmatch(r'\s*(?:protected\s+)?namespace\s+(\S+)\s*',l)
  if a:z.append(a[1]);continue
  if re.fullmatch(r'\s*end(?:\s+(\S+))?\s*',l):
   if not z:raise Exception(('unmatched end',m,l))
   z.pop()
 return z
keeper=[]
for i,g in enumerate(batches):
 needed=set.union(*(deps[m] for m in g));assert all(m in extern or by[m]<=i for m in needed)
 imported={getname(by[m]) for m in needed if m not in extern and by[m]<i}|set.union(*(external[m] for m in g))|(extern & needed)
 rows=['-- MODIFIED source layout / imports for Lean 4.32.2 by the RegularJordan port.','-- Based on Kaito Ariga, kanicoro0/regular-polygon-dissection, '+pin+'.','-- Apache-2.0. See the vendor license and attribution.']+['import '+m for m in sorted(imported)];mp=[]
 for m in g:
  p=source[m];s=text[m];rows+=['','section','-- Source: '+p.as_posix()];st=len(rows)+1;rows+=['-- import hoisted: '+l.strip() if imp.fullmatch(l) else l for l in s.splitlines()];en=len(rows);z=stack(s);rows+=['end'+(' '+v if v else '') for v in reversed(z)]+['end'];mp.append({'module':m,'path':p.as_posix(),'first':st,'last':en,'unclosed':z,'original_sha256':hashlib.sha256((src/p).read_bytes()).hexdigest(),'port_sha256':hashlib.sha256(s.encode()).hexdigest()})
 probes={'PolygonDissection.CornerOrientation':['PolygonDissection.CornerOrientation.raw_face_side']};audit_names=[n for mod in g for n in probes.get(mod,[])];rows+=['#print axioms '+n for n in audit_names]
 key=getname(i);f=(out/P(*key.split('.'))).with_suffix('.lean');code='\n'.join(rows)+'\n';save_if_changed(f,code);keeper.append(dict(name=key,imports=sorted(imported),audit_names=audit_names,sha256=hashlib.sha256(code.encode()).hexdigest(),spans=mp))
save_if_changed(out/'chunks.json',json.dumps({'upstream':pin,'canonical_module':canon,'standalone_modules':sorted(extern),'root':opt.root,'chunks':keeper},indent=2)+'\n');print('SOURCES',len(order)+len(extern),'(standalone inputs:',sorted(extern),');',len(keeper),'same-kernel chunks; explicit external roots',len(set.union(*external.values())));print('group counts',[len(k['spans']) for k in keeper]);print('strong owner',getname(by['PolygonDissection.Research.RegularDissection']),'weak owner',getname(by[opt.root]));
