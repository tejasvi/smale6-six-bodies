#!/bin/bash
# compile_light.sh TEXT.lean MODULE LIGHT FOLDERS OUT        (needs: lean in PATH, Lean 4.35.0; LEAN_PATH = the folders of Mathlib and what it stands on)
# compiles a text whose imports have millions of files below them, without loading these millions.
# TEXT.lean  the text      MODULE  its module name      LIGHT  a list of modules, one a line: with everything below them they hold every definition that occurs in a statement which the text uses
# FOLDERS    a:b:c, folders with the compiled files of all modules that are needed (the direct imports of TEXT and what lies below LIGHT)      OUT  a new folder
# 1. every direct import of TEXT that does not lie below LIGHT is taken with all its constants, only its import list is cut to LIGHT (cut_import_lists.lean compares every constant and every stored axiom list)
# 2. everything at or below LIGHT is linked into one folder; the cut copies come beside it
# 3. Lean compiles TEXT over this folder: its kernel takes every theorem of TEXT. OUT/<module as path>.olean; the messages of Lean stand in OUT/lean.log
# The compiled file is the same, byte for byte, as over the whole files (it stores the names of its imports, not their contents), unless Lean gives a warning: that is stored with the path of the text.
# What this does NOT ask: whether the imported theorems are right. That is the matter of their own files.
main(){ set -uo pipefail; T=$1 M=$2 LL=$3 F=$4 O=$5; H=$(cd "$(dirname "$0")" && pwd); [ -e "$O" ] && { echo "STOP $O is there"; exit 2; }; mkdir -p "$O/cut" "$O/first"; F=$(echo "$F" | tr ':' '\n' | while read -r d; do (cd "$d" && pwd); done | paste -sd:); O=$(cd "$O" && pwd)
lean --run "$H/below.lean" "$LL" "$F" "$O/tree" ${MOST:-400000} | tail -n 1 | grep BELOW_DONE || { echo "STOP what lies below LIGHT"; exit 3; }
while IFS=$'\t' read -r p q; do mkdir -p "$(dirname "$q")"; ln -s "$p" "$q"; done < "$O/tree.links"
I=$(paste -sd, "$LL"); : > "$O/cut.list"; grep '^import ' "$T" | awk '{print $2}' | grep -v -E '^(Init|Std|Lean|Mathlib|Batteries|Aesop|Qq|ProofWidgets|ImportGraph|LeanSearchClient|Plausible)(\.|$)' | sort -u | while read -r m; do f=${m//.//}.olean; [ -e "$O/tree/$f" ] && continue; p=; for d in $(echo "$F" | tr ':' ' '); do [ -s "$d/$f" ] && { p=$d/$f; break; }; done; [ -n "$p" ] || { echo "$m" >> "$O/missing"; continue; }; printf '%s\t%s\t%s\t%s\n' "$m" "$p" "$I" "$O/cut/$f" >> "$O/cut.list"; done
[ -s "$O/missing" ] && { echo "STOP direct imports without a file: $(head -n 3 "$O/missing" | tr '\n' ' ')"; exit 4; }
if [ -s "$O/cut.list" ]; then lean --run "$H/cut_import_lists.lean" "$O/cut.list" | tail -n 1 | tee "$O/cut.say" | grep 'not equal 0;' || { echo "STOP cut copies"; cat "$O/cut.say"; exit 5; }; (cd "$O/cut" && find . -name '*.olean') | while read -r f; do mkdir -p "$O/tree/$(dirname "$f")"; cp "$O/cut/$f" "$O/tree/$f"; done; fi
p=${M//.//}; mkdir -p "$O/$(dirname "$p")" "$O/src/$(dirname "$p")"; cp "$T" "$O/src/$p.lean"; LEAN_PATH="$O/tree:${LEAN_PATH:-}" lean -DElab.async=false -R "$O/src" -o "$O/$p.olean" "$O/src/$p.lean" > "$O/lean.log" 2>&1; r=$?; echo "$M code $r errors $(grep -c 'error' "$O/lean.log")"; grep -A3 'depends on axioms' "$O/lean.log" | head -n 8; [ $r = 0 ] || { grep -m 3 error "$O/lean.log"; echo "NOT COMPILED"; exit 1; }; sha256sum "$O/$p.olean"; echo "COMPILED $M"; }
main "$@"; exit
