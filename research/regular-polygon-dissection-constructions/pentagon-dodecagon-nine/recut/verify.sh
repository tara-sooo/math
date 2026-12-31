#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
p=${1:-60601}
for name in connected separate
do
    "${CXX:-c++}" -std=c++17 -Wall -Wextra -O3 -DMOD="$p" "$name.cpp" -o "$tmp/$name"
    python3 boundaries.py "$p" "$name" > "$tmp/$name.in"
    if [ "$name" = connected ]
    then
        test "$(wc -l < "$tmp/$name.in")" -eq 1027
    else
        test "$(wc -l < "$tmp/$name.in")" -eq 7729
    fi
    "$tmp/$name" < "$tmp/$name.in"
done
