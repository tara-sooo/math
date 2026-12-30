import xml.etree.ElementTree as ET, re, itertools, math, glob, os



from functools import lru_cache
def paths(d):
 t=re.findall(r'[A-Za-z]|[-+]?(?:\d*\.\d+|\d+)(?:[Ee][-+]?\d+)?',d);pos=0; sub=[];here=None; out=[]
 while pos<len(t):
  if t[pos].isalpha():
   c=t[pos];pos+=1
   if c.upper()=='Z':
    if sub:sub.append(sub[0]);out.append(sub);here=sub[0];sub=[]
    continue
  if c.upper() in ['M','L']:
   pt=tuple(float(x) for x in t[pos:pos+2]);pos+=2
   if c.islower():pt=(pt[0]+(here or (0,0))[0],pt[1]+(here or (0,0))[1])
   if c.upper()=='M':
    if sub:out.append(sub)
    sub=[];c='l' if c=='m' else 'L'
  elif c.upper() in ['H','V']:
   z=float(t[pos]);pos+=1;pt=((z+here[0] if c=='h' else z),here[1]) if c.upper()=='H' else (here[0],(z+here[1] if c=='v' else z))
  else:raise ValueError(c)
  sub.append(pt); here=pt
 if sub:out.append(sub)
 return out
def mesh(n,cutoff=24500):
 filename=n+'.svg'; curves=[]; raw=[]
 for e in ET.parse(filename).iter():
  if e.tag.split('}')[-1]!='path':continue
  if e.get('stroke')=='none':continue
  pp=paths(e.get('d'))
  for p in pp:
   if min(x for x,y in p)>cutoff:continue
   if max(x for x,y in p)>cutoff:raise Exception('cross separator: '+filename)
   raw+=p
   if e.get('stroke')=='none':continue
   curves.append(p)
 xmin=min(x for x,y in raw);xmax=max(x for x,y in raw);ymin=min(y for x,y in raw);ymax=max(y for x,y in raw)
 if abs(xmin-1707)<25 and abs(xmax-22967)<25:xmin,xmax,ymin,ymax=1707,22967,5553,26813
 if abs(xmax-xmin-ymax+ymin)>3:raise Exception('not square: '+repr((filename,[xmin,xmax,ymin,ymax])))
 points=sorted(set(sum(curves,[]))); pp={};new=[]
 for p in points:
  near=[q for q in new if math.dist(p,q)<=2]
  if near:pp[p]=min(near,key=lambda q:math.dist(p,q))
  else:new.append(p);pp[p]=p
 S=set()
 for path in curves:
  for aa,bb in zip(path,path[1:]):
   a,b=pp[aa],pp[bb]
   if a==b:continue
   dx,dy=b[0]-a[0],b[1]-a[1]; l=math.hypot(dx,dy)
   v=[]
   for q in new:
    X,Y=q[0]-a[0],q[1]-a[1];t=(X*dx+Y*dy)/(l*l)
    if 0<=X*dx+Y*dy<=dx*dx+dy*dy and 400*(X*dy-Y*dx)**2<1089*(dx*dx+dy*dy):v.append((X*dx+Y*dy,q))
   v.sort()
   for (_,p),(_,q) in zip(v,v[1:]):
    if p!=q:S.add(tuple(sorted((p,q))))
 return sorted([[list(map(int,a)),list(map(int,b))] for a,b in S])
