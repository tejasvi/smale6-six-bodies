#!/bin/bash
# test.sh [FOLDER]: builds the program, compiles small files and asks it eight questions whose answers are known. Needs g++ and Lean 4.35.0 ("lean" in the PATH, or its path in the variable LEAN).
# FOLDER: an empty folder for the work (default: a new one). Last line: ALL 8 AS EXPECTED, or the number of the wrong ones; exit code 0 only in the first case.
set -u; H=$(cd "$(dirname "$0")" && pwd); O=${1:-$(mktemp -d)}; L=${LEAN:-lean}; mkdir -p "$O/a" "$O/b" "$O/kept" && cd "$O" || exit 2; n=0; bad=0
ask() { n=$((n+1)); if [ "$2" = "$3" ]; then echo "$n as expected: $1"; else bad=$((bad+1)); echo "$n WRONG: $1: $2 in place of $3"; fi; }
want() { awk -F'\t' -v k="$1" '$1 == k {print $2}' "$H/ANSWERS.tsv"; }
g++ -O2 -std=c++17 -pthread -o store "$H/../program/store.cpp" || exit 2
cp "$H/One.lean" a/One.lean; cp "$H/Other.lean" b/One.lean; cp "$H/Two.lean" Two.lean
( cd a && "$L" -o One.olean One.lean ) && ( cd b && "$L" -o One.olean One.lean ) || { echo "Lean did not compile the small files"; exit 2; }
A=1f0000000000
ask "the sum of the small file as Lean writes it" "$(sha256sum < a/One.olean | cut -c1-64)" "$(want fresh)"
ask "the sum of its kept form at the address $A" "$(./store a/One.olean $A kept/One.olean)" "$(want kept)"
ask "the address in the head of the kept file" "$(./store --address kept/One.olean)" "$A"
ask "Lean imports the kept form and finds the theorems, no axiom" "$(LEAN_PATH=kept "$L" Two.lean 2>&1)" "'uses_one' does not depend on any axioms"
[ "$(./store --sum a/One.olean 1f0000010000)" != "$(want kept)" ] && x=another || x=same; ask "another address gives another sum" $x another
[ "$(./store --sum b/One.olean $A)" != "$(want kept)" ] && x=another || x=same; ask "a file in which one theorem says something else gives another sum" $x another
./store --sum kept/One.olean $A > /dev/null 2>&1 && x=taken || x=refused; ask "a file that is in the kept form already" $x refused
./store --sum a/One.olean 1f0000000001 > /dev/null 2>&1 && x=taken || x=refused; ask "an address that is no multiple of 65,536" $x refused
[ $bad = 0 ] && echo "ALL $n AS EXPECTED" || echo "$bad OF $n WRONG"; [ $bad = 0 ]
