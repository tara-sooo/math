"""Instrument the fixed nonnegative search at its accepted terminal, without changing its filters."""
from pathlib import Path
s=Path('w4_nonnegative.cpp').read_text()
a='out[{nc>0,a,b,rf,e,ord,wsq}]++;return;'
b='''if(nc>0&&a==1&&b==0&&(ord==1||ord<e)){
   cout<<"A "<<he<<" "<<rf<<" "<<e<<" "<<ord<<" "<<gs[2].first.mask;
   for(int i=0;i<16;i++)cout<<" "<<sd[i]<<":"<<mm[i]<<":"<<bit[i];cout<<"\\n";
  }
  '''+a
assert s.count(a)==1
print(s.replace(a,b))
