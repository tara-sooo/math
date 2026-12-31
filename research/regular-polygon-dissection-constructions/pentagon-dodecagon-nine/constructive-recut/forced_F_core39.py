"""The old F barycenter must be vacated at phase 39/50 in any full recut
using the five fixed BCFIJ poses. This test does not assume a previous chart.
Endpoints and interiors are all strictly separated; proof uses the original field."""
from h_identity39 import *
def check():
 s,t,g,r=case39();p=s['F'];c=tuple(sum(v[j]for v in p)/len(p)for j in (0,1));small=tuple(add(c,times(ONE/1000,sub(z,c)))for z in p);Q=poly(prod(r['B'],g['F']),small);H=ccw(s['H']);assert twice(Q)>0
 def inplus(Q,P):return all(det(sub(b,a),sub(z,a)).sign()>0 for a,b in edges(ccw(P))for z in Q)
 def separated(P,Q):
  for m,n in ((P,Q),(Q,P)):
   for a,b in edges(ccw(m)):
    if all(det(sub(b,a),sub(z,a)).sign()<0 for z in n):return True
  return False
 assert inplus(Q,H)
 for i in 'CFIJ':
  Q0=poly(g[i],Q)
  for j in 'BCFIJH':assert separated(Q0,t[j]),('candidate must be strictly outside each target cell',i,j)
 assert set(poly(g['B'],Q))==set(poly(g['F'],small))
 print('EXACT: all of a 1/1000-scaled old F center maps under g_B^-1 g_F strictly inside source old H.')
 print('There only B can occur: strict separating edges for 4 other target moves x 6 target cells. Positive area forced B in target',float(twice(Q)/2))
 print('Consequently the five previous native-centered-core charts do not extend while retaining their F core; any successful fixed-five-move recut must vacate this open F core. Not a nine-piece exclusion.')
if __name__=='__main__':check()
