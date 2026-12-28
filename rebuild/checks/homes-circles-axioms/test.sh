#!/bin/bash
# test.sh [DIR]: writes the planted modules into a new folder and asks HomeTest.lean about them, then about the two right ones alone. Needs lean of Lean 4.35.0 in PATH. Last line: THE TEST IS AS EXPECTED
set -u; H=$(cd "$(dirname "$0")" && pwd); W=${1:-$H/try}; mkdir -p "$W" || exit 1; cp "$H/HomeTest.lean" "$H/PlantedHomes.lean" "$W/"; cd "$W" || exit 1; export LC_ALL=C.UTF-8
lean --run PlantedHomes.lean planted || exit 2
lean --run HomeTest.lean Init planted/list.tsv > all.txt; r=$?; grep -q "^modules " all.txt || { head -n 20 all.txt; echo "THE PROGRAM DID NOT RUN"; exit 3; }; echo "all: rc $r, $(tail -n 1 all.txt)"; grep -v '^modules' all.txt | LC_ALL=C sort > got.txt; cat got.txt
grep -E '^(HB|HRight)	' planted/list.tsv > right.tsv; lean --run HomeTest.lean Init right.tsv > right.txt; r=$?; echo "the two right ones: rc $r, $(tail -n 1 right.txt)"
cmp -s got.txt "$H/expected.txt" && [ $r = 0 ] && echo "THE TEST IS AS EXPECTED" || { echo "THE TEST IS NOT AS EXPECTED"; diff got.txt "$H/expected.txt"; exit 6; }
