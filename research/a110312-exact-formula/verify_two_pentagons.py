#!/usr/bin/env python3
"""Rebuild all four two-retained-pentagon obstruction certificates, using a temporary directory."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os, subprocess as sp, sys
root=Path(__file__).resolve().parent
def main():
 with TemporaryDirectory(prefix='oct-two-') as d:
  d=Path(d);rank=d/'modrank';sieve=d/'two_line_sieve';env=dict(os.environ,OPENBLAS_NUM_THREADS='1')
  for name in ('modrank','two_line_sieve'):
   sp.run([os.environ.get('CXX','c++'),'-O3','-std=c++17',str(root/(name+'.cpp')),'-o',str(d/name)],check=True)
  radial=sp.check_output([sys.executable,str(root/'two_residual_moments.py'),'--prime','113','--N','8','--degree','9','--rank-bin',str(rank)],env=env,text=True);print(radial,flush=True,end='')
  assert radial.count('rank 715')==4
  for pair in ('00','01','10','11'):
   print('folded pair',pair,flush=True);data=sp.check_output([sys.executable,str(root/'line_moment_input.py'),'41',*pair,'12'],env=env)
   fn=d/('line'+pair+'.txt')
   with fn.open('wb') as out:
    res=sp.run([str(sieve)],input=data,stdout=out,stderr=sp.PIPE,check=True)
   log=res.stderr.decode();print(log,end='',flush=True);assert 'rational survivors=0' in log
   q=sp.check_output([sys.executable,str(root/'two_line_moment_finish.py'),'--prime','41','--pair',pair,'--N','12','--file',str(fn),'--rank-bin',str(rank)],text=True,env=env);print(q,end='',flush=True)
   assert '220, 220)' in q and 'unresolved algebraic branches 0' in q
if __name__=='__main__':main()

