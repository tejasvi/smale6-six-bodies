#!/bin/bash
# bash make.sh MODULE OUT      writes the Lean text of MODULE to OUT/<its path>.lean, out of the certificates in data/ (program/write.py). If MODULE is a part of a long lift, all files of this lift are written at once.
# Every text is held against its SHA-256 in data/files.tsv; the program ends with a fault if one is another.
# The certificates come in certificates_1.tar, .. beside this file. When the block that a call needs is not in data/certificates/ yet, the call takes just this one member out of the .tar that holds it (written under a name with the process number, then renamed, so that many calls at once do no harm).
# Faster for many files, once:   for f in certificates_*.tar; do tar -xf "$f" -C data; done      (the blocks of the samples lie in data/ already)
[ $# -lt 2 ] || case "$2" in /*|-) ;; *) set -- "$1" "$PWD/$2" "${@:3}";; esac          # OUT as seen from where you call
set -u; o=$(mkdir -p "$2" && cd "$2" && pwd) || exit 1; cd "$(dirname "$0")" || exit 1
b=$(awk -F'\t' -v m="$1" '$1==m{print $2; exit}' data/files.tsv); c=$(awk -F'\t' -v b="$b" '$1==b{print $4; exit}' data/lifts.tsv); [ -n "$c" ] || { echo "no such file here: $1" >&2; exit 1; }
k="certificates/$c.jsonl.xz"
if [ ! -e "data/$k" ]; then
  for t in certificates_*.tar; do
    [ -f "$t" ] && tar -tf "$t" "$k" > /dev/null 2>&1 || continue
    mkdir -p data/certificates && tar -xOf "$t" "$k" > "data/$k.$$" && mv -f "data/$k.$$" "data/$k" || { echo "the block $c could not be taken out of $t" >&2; exit 1; }
    break
  done
  [ -e "data/$k" ] || { echo "the block $c of the certificates lies in none of the files certificates_*.tar beside make.sh (DATA.tsv names them)" >&2; exit 1; }
fi
exec python3 -B program/write.py "$1" "$o" all
