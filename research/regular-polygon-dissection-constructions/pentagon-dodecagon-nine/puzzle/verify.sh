#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 ../count.py > "$tmp/count"
python3 cover.py
python3 exact.py > "$tmp/table"
"${CXX:-c++}" -O3 -std=c++17 -Wall -Wextra interval.cpp -o "$tmp/interval"
"$tmp/interval" < "$tmp/table" > "$tmp/identities"
python3 exact.py "$tmp/identities"
