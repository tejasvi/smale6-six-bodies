#!/bin/bash
# bash make.sh MODULE OUT           writes the Lean text of MODULE to OUT/<its path>.lean
# bash make.sh PACKAGE.GROUP OUT    writes all texts of a group (the first two parts of the name, for instance P55N.LW100p)
# Needs g++ (C++17, x86-64, with libquadmath) and zstd.  The program is compiled once, into build/ here, or into
# OUT/.build when this folder cannot be written.
set -euo pipefail
m=$1
mkdir -p "$2"
o=$(cd "$2" && pwd)
cd "$(dirname "$0")"

b=build
{ mkdir -p $b && [ -w $b ]; } 2> /dev/null || b=$o/.build
mkdir -p "$b"
if [ ! -x "$b/tubes" ]; then
  g++ -std=c++17 -O2 -ffp-contract=off -o "$b/tubes.$$" program/tubes.cpp -lquadmath
  mv "$b/tubes.$$" "$b/tubes"
fi
if [ ! -s "$b/directions.tsv" ]; then
  zstd -dcq data/directions.tsv.zst > "$b/directions.$$"
  mv "$b/directions.$$" "$b/directions.tsv"
fi

g=$(cut -d. -f2 <<< "$m")
t=data/${m%%.*}/$g.tsv.zst
[ -s "$t" ] || { echo "no table for $m (looked for $t)" >&2; exit 1; }
w=$m
[ "$m" = "${m%%.*}.$g" ] && w=-  # a whole group
zstd -dcq "$t" | "$b/tubes" data/forms.txt "$b/directions.tsv" "$w" "$o"
