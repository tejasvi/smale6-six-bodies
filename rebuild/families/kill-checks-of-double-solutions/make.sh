#!/bin/bash
# make.sh MODULE OUT      writes the Lean text of one file GKK.<group>.P<j> to OUT/GKK/<group>/P<j>.lean
# Needs: bash, g++ (version 9 or later), python3, zstd. Reads only this folder; the two programs are compiled once into $BUILD (default OUT/.build).
set -eu; export LC_ALL=C; H=$(cd "$(dirname "$0")" && pwd); M=${1:?MODULE}; O=${2:?OUT}; mkdir -p "$O"; O=$(cd "$O" && pwd); B=${BUILD:-$O/.build}; mkdir -p "$B"
[ -x "$B/certmaker" ] || { g++ -std=c++17 -O2 -ffp-contract=off -o "$B/certmaker.$$" "$H/program/certmaker.cpp" && mv "$B/certmaker.$$" "$B/certmaker"; }
[ -x "$B/killtree" ] || { g++ -std=c++17 -O2 -ffp-contract=off -o "$B/killtree.$$" "$H/program/killtree.cpp" && mv "$B/killtree.$$" "$B/killtree"; }
case "$M" in GKK.*.P*) ;; *) echo "this folder writes the files GKK.<group>.P<number>, not $M" >&2; exit 2;; esac
g=${M#GKK.}; g=${g%.*}; j=${M##*.}; W=$(mktemp -d "$B/w.XXXXXX"); trap 'rm -r "$W"' EXIT
[ -s "$H/data/${g%%_*}.tsv.zst" ] || { echo "$M does not stand in the table" >&2; exit 3; }; zstd -dcq --long=27 "$H/data/${g%%_*}.tsv.zst" | awk -F'\t' -v m="${M#GKK.}" 'BEGIN{OFS="\t"} $1 == m {k = $2; f = $3; sub(/^[^\t]*\t[^\t]*\t/, ""); print k, f > w "/forms"; print > w "/table"}' w="$W"
[ -s "$W/table" ] || { echo "$M does not stand in the table" >&2; exit 3; }
"$B/certmaker" make "$H/program/systems" < "$W/table" > "$W/certs" 2> "$W/err" || { cat "$W/err" >&2; exit 4; }
cut -f2 "$W/forms" > "$W/f"; n=64; case "$g" in rest_*) n=256;; c*_k?_?_g0) n=200;; esac   # the most cells of a tree, as in our searches
"$B/killtree" "$W/certs" "$W/f" "$W/trees" 0 "$(wc -l < "$W/f")" $n > "$W/log" 2>&1
mkdir -p "$O/GKK/$g"; python3 -I "$H/program/print_kill.py" "$M" "$W/certs" "$W/forms" "$W/trees" "$W/text"; cp "$W/text" "$O/GKK/$g/.$j.lean.part$$"; mv "$O/GKK/$g/.$j.lean.part$$" "$O/GKK/$g/$j.lean"
s=$(sha256sum < "$O/GKK/$g/$j.lean" | cut -c1-64); p=$(zstd -dcq "$H/data/sums.tsv.zst" 2> "$W/unpack" | awk -F'\t' -v m="$g.$j" '$1 == m {print $2; exit}')
[ "$s" = "$p" ] || { echo "$M: the text has other last digits than the published one (SHA-256 $s, published $p)" >&2; exit 3; }
