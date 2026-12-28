#!/bin/bash
# test.sh [FOLDER]: compiles three small parts, puts them together and asks nine questions whose answers are known. Needs Lean 4.35.0 ("lean" in the PATH, or its path in the variable LEAN).
# Last line: ALL 9 AS EXPECTED, or the number of the wrong ones; exit code 0 only in the first case.
set -u; export LC_ALL=C; H=$(cd "$(dirname "$0")" && pwd); P=$H/../program; O=${1:-$(mktemp -d)}; L=${LEAN:-lean}; mkdir -p "$O/src/T" "$O/lib/T" "$O/wrong/T" "$O/out" && cd "$O" || exit 2; n=0; bad=0
ask() { n=$((n+1)); if [ "$2" = "$3" ]; then echo "$n as expected: $1"; else bad=$((bad+1)); echo "$n WRONG: $1: $2 in place of $3"; fi; }
want() { awk -F'\t' -v k="$1" '$1 == k {print $2}' "$H/ANSWERS.tsv"; }
cp "$H"/T/*.lean src/T/; cp "$H/Use.lean" .
( cd src && for x in A B C; do LEAN_PATH="$O/lib" "$L" -o "$O/lib/T/$x.olean" "T/$x.lean" || exit 1; done ) && ( cd "$H/wrong" && "$L" -o "$O/wrong/T/W.olean" T/A.lean ) || { echo "Lean did not compile the small files"; exit 2; }
printf 'T.A\nT.B\nT.C\n' > parts; printf 'T.B\nT.A\nT.C\n' > other; printf 'T.A\nT.B\n' > less; printf 'T.A\nT.B\nT.C\nT.W\n' > clash; printf 'Init\n' > imports; : > none
put() { "$L" --run "$P/assemble.lean" "$1" "$2" imports Whole "$3" log 2> err; }
sum() { sha256sum < "$1" | cut -c1-64; }
ask "three parts become one file" "$(put lib parts out/Whole.olean)" "Whole: 3 parts, 4 declarations, 0 theorems held by several parts, 1 imports"
ask "its sum" "$(sum out/Whole.olean)" "$(want whole)"
ask "the file holds the declarations of the parts and nothing else" "$("$L" --run "$P/check.lean" out/Whole.olean lib parts none | sed 's/.*: //')" SAME
ask "Lean imports it and finds the theorems, no axiom" "$(LEAN_PATH=out "$L" Use.lean 2>&1)" "'use' does not depend on any axioms"
put lib other out/Other.olean > /dev/null; [ "$(sum out/Other.olean)" != "$(want whole)" ] && x=another || x=same; ask "another order of the parts gives another sum" $x another
put lib less out/Less.olean > /dev/null; ask "a file without one of the parts is not the same" "$("$L" --run "$P/check.lean" out/Less.olean lib parts none | tail -n 1 | sed 's/.*: //')" "NOT THE SAME"
ask "a file with more than the parts is not the same" "$("$L" --run "$P/check.lean" out/Whole.olean lib less none | tail -n 1 | sed 's/.*: //')" "NOT THE SAME"
put lib:wrong clash out/Clash.olean > /dev/null && x=taken || x=refused; ask "two parts that give one name to two different theorems" $x refused
printf 'T.A\nT.X\n' > gone; put lib gone out/Gone.olean > /dev/null && x=taken || x=refused; ask "a part that is not there" $x refused
[ $bad = 0 ] && echo "ALL $n AS EXPECTED" || echo "$bad OF $n WRONG"; [ $bad = 0 ]
