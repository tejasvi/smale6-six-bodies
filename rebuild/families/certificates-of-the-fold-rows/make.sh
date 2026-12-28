#!/bin/bash
# bash make.sh MODULE OUT              the Lean text of one module, at OUT/<its path>.lean (about a second)
# bash make.sh --all OUT [PROCESSES]   all of them (some 100 GB of text)
# bash make.sh --sums [PROCESSES]      module and SHA-256 of every text on standard output, no text is written
# bash make_many.sh NAMES OUT [PROCESSES]   the modules named in the file NAMES, one a line
# Needs a C++ compiler (g++ or clang++) and zstd, on an x86-64 processor. The program is compiled once and kept in the folder for temporary files, never here.
set -euo pipefail; export LC_ALL=C
case "${1:-}" in --all) mkdir -p "$2"; set -- "$1" "$(readlink -f "$2")" "${@:3}";; W0AB.*) mkdir -p "$2"; set -- "$1" "$(readlink -f "$2")";; --many) mkdir -p "$3"; set -- "$1" "$(readlink -f "$2")" "$(readlink -f "$3")" "${@:4}";; esac
cd "$(dirname "$(readlink -f "$0")")"; S=program/fold_certificates.cpp
B=${TMPDIR:-/tmp}/fold_certificates_$(sha256sum "$S" | cut -c1-16)_$(id -u)
if [ ! -x "$B" ]; then t=$(mktemp "$B.XXXXXX"); f=-O3; grep -q -w fma /proc/cpuinfo 2> /dev/null && grep -q -w avx2 /proc/cpuinfo && f="-O3 -march=x86-64-v3"; "${CXX:-g++}" $f -ffp-contract=off -std=c++17 -o "$t" "$S"; chmod 755 "$t"; mv "$t" "$B"; fi
frame() { dd if="data/$1" bs=1M iflag=skip_bytes,count_bytes skip="$2" count="$3" status=none | zstd -dcq; }; export -f frame; export B
case "${1:-}" in
  --all) export O=$2; cut -f3-5 data/index.tsv | xargs -P "${3:-1}" -d '\n' -I{} bash -c 'set -euo pipefail; IFS=$'"'"'\t'"'"' read -r f o n <<< "{}"; frame "$f" "$o" "$n" | "$B" write data/programs /dev/stdin "$O"';;
  --sums) cut -f3-5 data/index.tsv | xargs -P "${2:-1}" -d '\n' -I{} bash -c 'set -euo pipefail; IFS=$'"'"'\t'"'"' read -r f o n <<< "{}"; x=$(frame "$f" "$o" "$n" | "$B" sums data/programs -); printf "%s\n" "$x"';;
  --many) export O=$3; T=$(mktemp -d "${TMPDIR:-/tmp}/names.XXXXXX"); trap 'rm -r "$T"' EXIT; e=0
    sort -u "$2" | awk -F'\t' -v d="$T" 'FNR == NR {a[NR] = $1; b[NR] = $2; c[NR] = $3 "\t" $4 "\t" $5; n = NR; next} BEGIN {i = 1} $1 == "" {next} {while (i <= n && (b[i] "") < ($1 "")) i++; if (i > n || (a[i] "") > ($1 "")) {print "no such module: " $1 > "/dev/stderr"; bad = 1; next} if (i != last) {if (last) close(d "/" last); print c[i] "\t" d "/" i > (d "/pieces"); last = i} print $1 > (d "/" i)} END {exit bad}' data/index.tsv - || e=1
    [ ! -s "$T/pieces" ] || xargs -a "$T/pieces" -P "${4:-$(nproc)}" -d '\n' -I{} bash -c 'set -euo pipefail; IFS=$'"'"'\t'"'"' read -r f o n q <<< "{}"; frame "$f" "$o" "$n" | "$B" write data/programs /dev/stdin "$O" "@$q"' || e=1
    exit $e;;
  W0AB.*) r=$(awk -F'\t' -v m="$1" '($1 "") <= (m "") && (m "") <= ($2 "") {print $3, $4, $5; exit}' data/index.tsv); [ -n "$r" ] || { echo "no such module: $1" >&2; exit 1; }; read -r f o n <<< "$r"; frame "$f" "$o" "$n" | "$B" write data/programs /dev/stdin "$2" "$1";;
  *) grep '^# bash' "$0" >&2; exit 2;;
esac
