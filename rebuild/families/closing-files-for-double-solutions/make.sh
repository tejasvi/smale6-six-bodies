#!/bin/bash
# make.sh MODULE OUT           writes the Lean text of MODULE to OUT/<its path>.lean, byte for byte ours
# make.sh @LIST OUT [LANES]    every module of the file LIST (one name a line)
# make.sh all OUT [LANES]      all 898,593 files
# Three kinds of files: the inclusion files Q<number> of the strip at tau = 1 (names/strip_inclusions.zst) are made from box and root of their certificates; the 428 closing files of the strip
# (names/strip_closing_files.txt) are kept as texts; all others (names/searched.zst) are printed from the tables data/*.book.zst, which hold their numbers in a short form.
# Needs bash, python3 (3.13 or later), zstd, tar, and g++ 9 or later for the inclusion files; reads only this folder. Compiled once into $BUILD (default OUT/.build).
# search.sh is the other way: it searches the inner files of a closing file anew.
set -eu; export LC_ALL=C; H=$(cd "$(dirname "$0")" && pwd); M=${1:?MODULE}; O=${2:?OUT}; N=${3:-1}; mkdir -p "$O"; O=$(cd "$O" && pwd); B=${BUILD:-$O/.build}; P=$H/program
case "$M" in
  all|@*) W=$(mktemp -d); trap 'rm -r "$W"' EXIT; { cat "$H/names/strip_closing_files.txt"; zstd -dcq "$H/names/strip_inclusions.zst"; } > "$W/strip"; : > "$W/a"; : > "$W/b"
    if [ "$M" = all ]; then cat "$W/strip" > "$W/a"; echo all > "$W/b"; else awk -v a="$W/a" -v b="$W/b" 'NR == FNR {s[$1] = 1; next} NF {print $1 > (($1 in s) ? a : b)}' "$W/strip" "${M#@}"; fi
    if [ -s "$W/a" ]; then q=$(grep -m 1 '\.Q[0-9]*$' "$W/a" || true); [ -z "$q" ] || bash "$0" "$q" "$O"; xargs -P "$N" -I{} bash "$0" {} "$O" < "$W/a"; fi
    if [ "$M" = all ]; then python3 -I -B "$P/tables/print_texts.py" "$H/data" "$O" all "$N"; elif [ -s "$W/b" ]; then python3 -I -B "$P/tables/print_texts.py" "$H/data" "$O" "@$W/b" "$N"; fi; exit 0;;
esac
g=${M#GKM.}; j=${g##*.}; g=${g%.*}
check() { s=$(sha256sum < "$O/GKM/$g/$j.lean" | cut -c1-64); p=$(zstd -dcq "$H/data/sums_of_the_strip.tsv.zst" 2> /dev/null | awk -F'\t' -v m="$M" '$1 == m {print $2; exit}' || true); [ "$s" = "$p" ] || { echo "$M: the text is not the published one (SHA-256 $s, published $p)" >&2; exit 3; }; }
if grep -qxF "$M" "$H/names/strip_closing_files.txt"; then mkdir -p "$O/GKM/$g"; t=$O/GKM/$g/.$j.lean.part$$; tar --use-compress-program=unzstd -xOf "$H/data/strip_closing_files.tar.zst" "GKM/$g/$j.lean" > "$t"; mv "$t" "$O/GKM/$g/$j.lean"; check; exit 0; fi
case "$j" in Q*) if zstd -dcq "$H/names/strip_inclusions.zst" 2> /dev/null | grep -xF "$M" > /dev/null; then
  K=$B/exact; mkdir -p "$B"; W=$(mktemp -d "$B/w.XXXXXX"); trap 'rm -r "$W"' EXIT
  if [ ! -e "$K/ready" ]; then T=$K.$$; mkdir -p "$T"; cp "$P"/{inclusion,gen_ref_v3,gen_ref_k80}.py "$T/"; cp -r "$P/systems" "$T/"; g++ -std=c++17 -O2 -ffp-contract=off -o "$T/certmaker" "$P/certmaker.cpp"; : > "$T/ready"; mv -T "$T" "$K" 2> /dev/null || rm -r "$T"; fi   # built aside, into place in one step
  zstd -dcq --long=27 "$H/data/inclusions.tsv.zst" 2> "$W/unpack" | awk -F'\t' -v m="$g.$j" '$1 == m {sub(/^[^\t]*\t/, ""); print; f = 1; next} f {exit}' > "$W/table" || true
  python3 -I "$K/inclusion.py" "$M" "$W/table" "$O" "$K" "$W/w"; check; exit 0; fi;; esac
exec python3 -I -B "$P/tables/print_texts.py" "$H/data" "$O" "$M"
