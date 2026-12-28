#!/bin/bash
# bash make.sh MODULE OUT              the Lean text of one module, at OUT/<its path>.lean (about a second)
# bash make.sh --all OUT [PROCESSES]   all 1,636,556 of them (about 855 GB of text)
# bash make.sh --sums [PROCESSES]      module, SHA-256 and length of every text on standard output, no text is written
# Needs a C++ compiler (g++ or clang++) and zstd, on an x86-64 processor. The program is compiled once and kept in the folder for temporary files, never here.
set -euo pipefail; export LC_ALL=C; H=$(dirname "$(readlink -f "$0")"); O=; if [ $# -ge 2 ] && [ "$1" != --sums ]; then mkdir -p "$2"; O=$(readlink -f "$2"); export O; fi; cd "$H"; S=program/root_certificates.cpp
B=${TMPDIR:-/tmp}/root_certificates_$(sha256sum "$S" | cut -c1-16)_$(id -u)
if [ ! -x "$B" ]; then t=$(mktemp "$B.XXXXXX"); f=-O3; grep -q -w fma /proc/cpuinfo 2> /dev/null && grep -q -w avx2 /proc/cpuinfo && f="-O3 -march=x86-64-v3"; "${CXX:-g++}" $f -ffp-contract=off -std=c++17 -o "$t" "$S"; chmod 755 "$t"; mv "$t" "$B"; fi
frame() { [ -s "data/$1" ] || { echo "data/$1 is not here yet; it is a file of its own, DATA.tsv says where it lies" >&2; return 3; }; dd if="data/$1" bs=1M iflag=skip_bytes,count_bytes skip="$2" count="$3" status=none | zstd -dcq; }; export -f frame; export B
case "${1:-}" in
  --all) [ -n "$O" ] || { grep '^# bash' "$0" >&2; exit 2; }; cut -f3-5 data/index.tsv | xargs -P "${3:-1}" -d '\n' -I{} bash -c 'set -euo pipefail; IFS=$'"'"'\t'"'"' read -r f o n <<< "{}"; frame "$f" "$o" "$n" | "$B" write data/programs /dev/stdin "$O"';;
  --sums) cut -f3-5 data/index.tsv | xargs -P "${2:-1}" -d '\n' -I{} bash -c 'set -euo pipefail; IFS=$'"'"'\t'"'"' read -r f o n <<< "{}"; x=$(frame "$f" "$o" "$n" | "$B" sums data/programs -); printf "%s\n" "$x"';;
  FLW494.*) [ -n "$O" ] || { grep '^# bash' "$0" >&2; exit 2; }; r=$(awk -F'\t' -v m="$1" '($1 "") <= (m "") && (m "") <= ($2 "") {print $3, $4, $5; exit}' data/index.tsv); [ -n "$r" ] || { echo "no such module: $1" >&2; exit 1; }; read -r f o n <<< "$r"; frame "$f" "$o" "$n" | "$B" write data/programs /dev/stdin "$O" "$1";;
  *) grep '^# bash' "$0" >&2; exit 2;;
esac
