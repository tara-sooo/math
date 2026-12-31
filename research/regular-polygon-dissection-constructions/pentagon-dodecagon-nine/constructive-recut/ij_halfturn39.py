"""Row 7, tau=39/50, selector 014: rigorous algebra behind removing colors I,J.
A source S and normalized target T=g_I^-1(target) admit a complete I/J measurable
matching iff S counts equal T counts on every half-turn orbit a.e. For regular-closed
polygonal sets, closure and their finite boundary arrangements yield a polygonal
partition, not necessarily connected Jordan pieces. No record claimed."""
from h_identity39 import *
s,t,g,r=case39();h=prod(r['I'],g['J']);assert h[1:]==((-ONE,ZERO),1) and prod(h,h)==E and h!=E
assert all(ev(h,ev(h,z))==z for k in 'BCFIJH'for z in s[k])
c=times(ONE/2,h[0]);assert ev(h,c)==c
print('Exact nontrivial halfturn g_I^-1 g_J, center approximation',float(c[0]),float(c[1]),'order two; does not prove a full five-piece partition.')
