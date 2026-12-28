#!/bin/bash
# run.sh BULK: three module files that a program inside Lean has made with the kernel's check switched off. Lean compiles all three without a word, and "#print axioms" shows nothing. Needs lean in PATH; writes by-pass/out. Last line: ALL n AS EXPECTED
set -u; export LC_ALL=C.UTF-8; T=$(cd "$(dirname "$0")" && pwd); X=$(cd "$(dirname "$1")" && pwd)/$(basename "$1"); O=$T/out; mkdir "$O" || { echo "folder $O stands already"; exit 2; }; export LEAN_SYSROOT=${LEAN_SYSROOT:-$(lean --print-prefix)}; cd "$O" || exit 2; mkdir t cuts; cp "$T"/*.lean .; lean -o t/LB.olean LB.lean || exit 2
for m in AD1 AD2 AD3; do LEAN_PATH=$O/t lean -o t/$m.olean $m.lean || exit 2; done; printf 'import AD1\nimport AD2\n#print axioms ad1\n#print axioms ad2\n' > ax.lean; LEAN_PATH=$O/t lean ax.lean; printf 'Init\nLean\n' > base.txt; printf 'LB\nAD1\nAD2\nAD3\n' > l.txt
LEAN_PATH=$O/t "$X" base.txt l.txt 1 > full.tsv 2> full.err; LEAN_PATH=$O/t LOGIC=1 CUTS=$O/cuts "$X" base.txt l.txt 1 > logic.tsv 2> logic.err; n=0; bad=0
is() { n=$((n + 1)); w=$(awk -F'\t' -v m="$2" '$1 == m {print $7}' $1.tsv); case "$w" in "$3"*) echo "as expected   $1 $2: ${w:0:150}";; *) bad=$((bad + 1)); echo "NOT EXPECTED  $1 $2 wanted $3, came ${w:0:150}";; esac; }
is full AD1 REFUSED; is full AD2 REFUSED; is full AD3 ok; is logic AD1 REFUSED; is logic AD2 "LOGIC ok, left 1 computations"; is logic AD3 "LOGIC ok, left 0 computations"
[ $bad = 0 ] && echo "ALL $n AS EXPECTED" || echo "$bad OF $n NOT AS EXPECTED"
