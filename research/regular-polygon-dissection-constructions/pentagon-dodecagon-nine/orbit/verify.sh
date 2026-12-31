#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for prog in disks connected grid rim
do
    "${CXX:-c++}" -O3 -std=c++17 -Wall -Wextra "$prog.cpp" -o "$tmp/$prog"
done
python3 pack.py > "$tmp/data"
"$tmp/disks" 5 8000 256 < "$tmp/data"
"$tmp/disks" 6 1800 256 < "$tmp/data" > "$tmp/partial" || test "$?" -eq 1
test "$(wc -l < "$tmp/partial")" -eq 65
python3 domains.py "$tmp/partial" > "$tmp/choices"
"$tmp/connected" "$tmp/choices" 2000 10 < "$tmp/data" > "$tmp/candidates"
test "$(wc -l < "$tmp/candidates")" -eq 15
"$tmp/grid" "$tmp/candidates" 400 < "$tmp/data" > "$tmp/a"
"$tmp/grid" "$tmp/a" 800 < "$tmp/data" > "$tmp/b"
python3 rim.py "$tmp/b" > "$tmp/rims"
"$tmp/rim" "$tmp/b" "$tmp/rims" 6 < "$tmp/data" > "$tmp/c"
cut -d' ' -f1-4 "$tmp/c" > "$tmp/d"
diff -u pending.txt "$tmp/d"
echo "Checked remaining motion tuples"
