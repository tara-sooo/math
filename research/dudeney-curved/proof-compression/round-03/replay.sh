#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
cd "$tmp"
python3 "$here/gen.py" 2 > models.txt
g++ -O3 -std=c++17 "$here/check.cpp" -o check
./check 2 < models.txt > canonical.out
cat canonical.out
cat > expected <<'EOF'
pass 0 models 40 covers 1136 complete missing-event pairings 4248 palette-ok 2560 survivors 0
pass 1 models 126 covers 13193 complete missing-event pairings 86740 palette-ok 57208 survivors 0
pass 2 models 128 covers 129892 complete missing-event pairings 2356828 palette-ok 1569180 survivors 0
EOF
cmp expected canonical.out
# Controls: disable exterior symmetry reduction; disable palette pruning and
# independently verify the sign of each integer dual score by fourth powers.
python3 - "$here" <<'PY'
import sys
from pathlib import Path
root=Path(sys.argv[1]); g=(root/'gen.py').read_text(); c=(root/'check.cpp').read_text()
old='if w!=min([w[i:]+w[:i] for i in range(n)]+[refl[i:]+refl[:i] for i in range(n)]):return'
assert g.count(old)==1
Path('gen_nosym.py').write_text(g.replace(old,'if False:return'))
old='if(!possiblePalette(z,rem))return false;'
assert c.count(old)==1
c=c.replace(old,'// independent replay: no palette lower-bound pruning')
old='int s=sgscore(u,v);if(s<=0)'
assert c.count(old)==1
c=c.replace(old,'int s=sgscore(u,v);int ex=0;if(u==0)ex=(v>0)-(v<0);else if(v==0 || (u>0)==(v>0))ex=(u>0)-(u<0);else{int a=2*abs(u),b=abs(v),dif=a*a*a*a-3*b*b*b*b;ex=((dif>0)-(dif<0))*((u>0)-(u<0));}if(ex!=s)abort();if(s<=0)')
Path('check_noprune.cpp').write_text(c)
PY
g++ -O3 -std=c++17 check_noprune.cpp -o check_noprune
./check_noprune 2 < models.txt > noprune.out
cat noprune.out
cat > expected <<'EOF'
pass 0 models 40 covers 1136 complete missing-event pairings 4444 palette-ok 2560 survivors 0
pass 1 models 126 covers 13193 complete missing-event pairings 95157 palette-ok 57208 survivors 0
pass 2 models 128 covers 129892 complete missing-event pairings 2682794 palette-ok 1569180 survivors 0
EOF
cmp expected noprune.out
python3 gen_nosym.py 2 > models_nosym.txt
./check 2 < models_nosym.txt > nosym.out
cat nosym.out
cat > expected <<'EOF'
pass 0 models 496 covers 9120 complete missing-event pairings 28136 palette-ok 16848 survivors 0
pass 1 models 942 covers 74064 complete missing-event pairings 512028 palette-ok 341712 survivors 0
pass 2 models 312 covers 325944 complete missing-event pairings 5841368 palette-ok 3884664 survivors 0
EOF
cmp expected nosym.out
printf '%s\n' 'All three finite enumeration checks matched expected output.'
