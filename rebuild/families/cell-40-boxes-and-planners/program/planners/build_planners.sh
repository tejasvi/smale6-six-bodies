#!/bin/bash
# build_planners.sh DIR LANES STAGE.. : the search programs (planners) of cell 40 (inputs 30 and 31), made again from their Lean and C texts.
#
# A command such as "i41p .." hands its box to one of these programs while Lean compiles a module; the program answers with a plan, Lean builds the
# proof from the plan and the kernel checks it. The programs are search programs only: nothing in the proof rests on them.
#
# NEEDED: Lean 4.35.0 (LEAN_HOME, with bin/lean and bin/leanc), Mathlib and its packages compiled (MATHLIB_PACKAGES = .lake/packages), and the compiled
#         library of cell 40 (LIBRARY = one folder with the .olean files of the modules in NEEDED_LIBRARY.tsv; files or links). Stage fast needs only
#         LEAN_HOME, g++ and ld. DIR = this folder, it is written into: work in a copy.
# STAGES, in this order
#   fast   the three objects with fast whole-number kernels, from the C++ texts in fast/ (list fast/OBJECTS: object, main text, list of name spaces, sum of
#          the kept object); g++ 15.2.0 gives the kept bytes. It may run on another machine than the other stages, in the same folder
#   lib    the library modules of LIB_MODULES (texts in lib/, in an order of import): Lean text -> C -> object. A compiled file goes beside the C text; when LIBRARY
#          has the module already, the two are compared (column 3 of LIB.tsv), else the new one is used
#   comp   for each program in src/<name>: its own modules in the order of the file MODULES -> C -> objects, and its two small C files when it has them
#   link   objects in front (file FRONT), all modules in the order of the first link (file LINK), empty initializers for the library modules of Mathlib,
#          cpuid_zen5.c; the sum of the program is held against KEPT.tsv: table RESULT.tsv (SAME_BYTES / OTHER_BYTES). bin/<name> leads to the program
# lean.h writes the path of its own file into some of the programs; LEAN_PREFIX (default /lean) stands there in place of the folder LEAN_HOME, so the bytes do not depend on
#          it. RESULT.tsv compares with the third column of KEPT.tsv, with another LEAN_PREFIX with the second (the programs as they were used for the proof).
# A file NAMES in this folder (one program a line) limits comp and link to these programs.
# src/<name>/BUILD_NAME: the name under which the program was linked first; it stands in the program as the name of a small C file, so it is used again.
set -u; W=$1 LN=$2; shift 2; cd "$W" || exit 1; W=$PWD; export LC_ALL=C OMP_NUM_THREADS=1
T=$(cd "${LEAN_HOME:?}" && pwd -P); CM=-fmacro-prefix-map=$T=${LEAN_PREFIX:-/lean}; F=${MATHLIB_PACKAGES:-}; R=${LIBRARY:-}; FZ=; [ -x "$T/bin/leanc" ] || { echo "STOP: no leanc in LEAN_HOME"; exit 3; }
case " $* " in *" lib "*|*" comp "*)
for p in batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible mathlib; do d=$F/$p/.lake/build/lib/lean; [ -d "$d" ] || { echo "STOP: no $d"; exit 3; }; FZ=$FZ:$d; done
[ -d "$R" ] || { echo "STOP: no folder LIBRARY"; exit 3; };; esac
KC=3; [ "${LEAN_PREFIX:-/lean}" = /lean ] || KC=2; export KC; mkdir -p tmp log c lib_o; export W T CM FZ R TMPDIR=$W/tmp; t0=$(date +%s); say() { echo "$(date -u +%T) +$(( $(date +%s)-t0 ))s $*"; }

# -std .. -fPIC: as the objects were made for the proof; the routines of libgcc for wide integers go into the object
one_fast() { IFS=$'\t' read -r o s n k <<< "$1"; d=$W/c/$o; mkdir -p "$d"; cp "$W"/fast/*.cpp "$W"/fast/*.h "$W"/fast/*.inc "$d"/ && cp "$W/fast/$n" "$d/spaces.inc" || return 1
  (cd "$d" && g++ -std=gnu++20 -O2 -fno-exceptions -fno-rtti -fno-threadsafe-statics -fpermissive -w -DNDEBUG -march=x86-64-v3 -fwrapv -fno-stack-protector -fPIC "$CM" "-I$T/include" -c -o "$s.tmp.o" "$s.cpp" &&
    ld -r -o "../$o.o" "$s.tmp.o" "$(g++ -print-libgcc-file-name)") > "$W/log/$o.log" 2>&1 || { printf '%s\tFAILED\t%s\n' "$o" "$(head -c 200 "$W/log/$o.log" | tr '\n' ' ')"; return 1; }
  h=$(sha256sum "$W/c/$o.o" | cut -c1-64); [ "$h" = "$k" ] && q=SAME_BYTES || q=OTHER_BYTES; printf '%s\t%s\t%s\n' "$o" "$q" "$h"; }; export -f one_fast
fast() { command -v g++ > log/gxx.where && command -v ld >> log/gxx.where || { echo "STOP: stage fast needs g++ and ld"; exit 4; }
  tr '\n' '\0' < fast/OBJECTS | xargs -0 -r -n 1 -P "$LN" bash -c 'one_fast "$1"' _ > FAST.tsv; sort -o FAST.tsv FAST.tsv; cat FAST.tsv; grep -q FAILED FAST.tsv && { echo "STOP: stage fast"; exit 4; }
  say "fast objects: $(grep -c SAME_BYTES FAST.tsv) of $(wc -l < fast/OBJECTS) with the kept bytes"; }

# one folder of links in front of every search path: Lean takes the first folder that has a package at all
farm() { [ -d root ] && return; : > log/library.lst; : > log/missing.lst
  while IFS=$'\t' read -r m w; do f=${m//.//}.olean; if [ -e "$R/$f" ]; then echo "$f" >> log/library.lst; elif [ "$w" != "only in lib/" ]; then echo "$m" >> log/missing.lst; fi; done < <(grep -v '^#' NEEDED_LIBRARY.tsv)
  [ -s log/missing.lst ] && { echo "STOP: LIBRARY has no compiled file for $(wc -l < log/missing.lst) of the modules in NEEDED_LIBRARY.tsv (list log/missing.lst), the first: $(head -n 3 log/missing.lst | tr '\n' ' ')"; exit 5; }
  mkdir root; awk '{d=$0; if (!sub(/\/[^\/]*$/,"",d)) d="."; if (!(d in s)) {s[d]=1; print d}}' log/library.lst | (cd root && xargs -r mkdir -p); awk -v r="$R" '{print r "/" $0; print "root/" $0}' log/library.lst | xargs -r -n 2 -P 8 ln -s; say "library folder: $(wc -l < log/library.lst) compiled files"; }

one_lib() { m=$1; r=${m//.//}; n=${m//./_}; o=$W/lib_o/$n.olean; t=$(date +%s)
  LEAN_PATH=$W/root$FZ "$T/bin/lean" -j 1 -DElab.async=false -R "$W/lib" -o "$o" -c "$W/c/$n.c" "$W/lib/$r.lean" > "$W/log/$n.log" 2>&1; rc=$?
  [ $rc = 0 ] || { printf '%s\tLEAN_%s\t%s\n' "$m" "$rc" "$(grep -m1 error "$W/log/$n.log" | cut -c1-200)"; return 1; }
  "$T/bin/leanc" "$CM" -c -O3 -DNDEBUG -o "$W/c/$n.o" "$W/c/$n.c" > "$W/log/$n.clog" 2>&1 || { printf '%s\tCC\t-\n' "$m"; return 1; }
  if [ -e "$W/root/$r.olean" ]; then if cmp -s "$o" "$W/root/$r.olean"; then q=SAME_FILE_AS_LIBRARY; else q=OTHER_FILE_THAN_LIBRARY; fi; else mkdir -p "$W/root/$(dirname "$r")"; ln -s "$o" "$W/root/$r.olean"; q=NOT_IN_LIBRARY; fi
  printf '%s\tOK\t%s\t%s\t%s\n' "$m" "$q" "$(( $(date +%s)-t ))" "$(sha256sum "$W/c/$n.o" | cut -c1-16)"; }; export -f one_lib
lib() { farm; : > LIB.tsv; cp LIB_MODULES log/lib.lst; while read -r m; do [ -e "root/${m//.//}.olean" ] || echo "$m"; done < log/lib.lst > log/first.lst; say "not in the library: $(tr '\n' ' ' < log/first.lst)"
  while read -r m; do one_lib "$m" >> LIB.tsv || { tail -n 1 LIB.tsv; echo "STOP: $m"; exit 5; }; done < log/first.lst   # their order is an order of import
  awk 'NR==FNR {s[$1]=1; next} !($1 in s)' log/first.lst log/lib.lst | xargs -r -P "$LN" -I{} bash -c 'one_lib {}' >> LIB.tsv
  "$T/bin/leanc" "$CM" -c -O2 -o c/cpuid_zen5.o fast/cpuid_zen5.c || exit 5; say "library: $(cut -f2,3 LIB.tsv | sort | uniq -c | tr '\n\t' '; ')"; awk -F'\t' '$2 != "OK"' LIB.tsv | head; }

sum_of() { (cd "$W/src/$1" && find . -type f \( -name '*.lean' -o -name '*.c' -o -name MODULES \) | sort | xargs sha256sum | sha256sum | cut -c1-64); }; export -f sum_of
one_comp() { x=$1; S=$W/src/$x; B=$W/b/$x; C=$B/c; if [ -d "$B" ]; then n=0; while [ -e "$W/old/$x.$n" ]; do n=$((n+1)); done; mkdir -p "$W/old"; mv "$B" "$W/old/$x.$n"; fi; mkdir -p "$C" "$B/root"; t=$(date +%s); own=" $(cut -d. -f1 "$S/MODULES" | sort -u | tr '\n' ' ') "
  for d in "$W"/root/*; do b=${d##*/}; if [[ "$own" == *" $b "* ]]; then mkdir -p "$B/root/$b"; find "$d" -maxdepth 1 -mindepth 1 -exec ln -s -t "$B/root/$b" {} +; else ln -s "$d" "$B/root/$b"; fi; done; for b in $own; do mkdir -p "$B/root/$b"; done
  while read -r m; do r=${m//.//}; n=${m//./_}; [ -L "$B/root/$r.olean" ] && unlink "$B/root/$r.olean"
    LEAN_PATH=$B/root$FZ "$T/bin/lean" -j 1 -DElab.async=false -R "$S" -o "$B/root/$r.olean" -c "$C/$n.c" "$S/$r.lean" > "$C/$n.log" 2>&1 || { printf '%s\tLEAN %s\t%s\n' "$x" "$m" "$(grep -m1 error "$C/$n.log" | cut -c1-260)"; return 1; }
    "$T/bin/leanc" "$CM" -c -O3 -DNDEBUG -o "$C/$n.o" "$C/$n.c" || { printf '%s\tCC %s\t-\n' "$x" "$m"; return 1; }; done < "$S/MODULES"
  [ ! -e "$S/scl_opt.c" ] || "$T/bin/leanc" "$CM" -c -O2 -o "$C/scl_opt.o" "$S/scl_opt.c" || return 1; [ ! -e "$S/scl_lp.c" ] || "$T/bin/leanc" "$CM" -c -O3 -o "$C/scl_lp.o" "$S/scl_lp.c" || return 1
  sum_of "$x" > "$B/COMPILED"; printf '%s\tcompiled\t%s s\n' "$x" "$(( $(date +%s)-t ))"; }; export -f one_comp
names() { if [ -s NAMES ]; then cat NAMES; else ls src; fi; }
comp() { mkdir -p b; names | while read -r x; do [ "$(cat "b/$x/COMPILED" 2>/dev/null)" = "$(sum_of "$x")" ] || echo "$x"; done | xargs -r -P "$LN" -I{} bash -c 'one_comp {}' > COMP.tsv; awk -F'\t' '$2 != "compiled"' COMP.tsv; say "compiled $(names | while read -r x; do [ -e "b/$x/COMPILED" ] && echo "$x"; done | wc -l) of $(names | wc -l)"; }

one_link() { x=$1; S=$W/src/$x; B=$W/b/$x; C=$B/c; t=$(date +%s); [ "$(cat "$B/COMPILED" 2>/dev/null)" = "$(sum_of "$x")" ] || { printf '%s\tNOT_COMPILED_FROM_THESE_TEXTS\t-\n' "$x"; return 1; }; exe=$(cat "$S/BUILD_NAME"); objs=(); cs=(); KF=()
  while read -r f; do if [ -e "$C/$f.o" ]; then KF+=("$C/$f.o"); else KF+=("$W/c/$f.o"); fi; done < "$S/FRONT"
  while read -r m; do n=${m//./_}; f=$W/c/$n; [ -e "$C/$n.o" ] && f=$C/$n; [ -s "$f.o" ] || { printf '%s\tNO_OBJECT %s\t-\n' "$x" "$m"; return 1; }; objs+=("$f.o"); cs+=("$f.c"); done < "$S/LINK"
  awk '{ while (match($0, /initialize_[A-Za-z0-9_]+\(uint8_t builtin\)/)) { x = substr($0, RSTART, RLENGTH); sub(/\(.*/, "", x); if ($0 ~ /^(LEAN_EXPORT |lean_object\* initialize_.*\{)/ && $0 ~ /\{/) d[x] = 1; else u[x] = 1; $0 = substr($0, RSTART + RLENGTH) } } END { for (x in u) if (!(x in d)) print x }' "${cs[@]}" | sort | awk '$1 !~ /^initialize_(Init|Std|Lean)(_|$)/' > "$C/$exe.lib_inits"
  { echo '#include <lean/lean.h>'; awk '{print "LEAN_EXPORT lean_object* " $1 "(uint8_t builtin) { return lean_io_result_mk_ok(lean_box(0)); }"}' "$C/$exe.lib_inits"; } > "$C/$exe.stub1.c"; "$T/bin/leanc" "$CM" -c -O2 -o "$C/$exe.stub1.o" "$C/$exe.stub1.c" || return 1
  st=("$C/$exe.stub1.o"); ZX=("$W/c/cpuid_zen5.o" -Wl,-z,muldefs)
  "$T/bin/leanc" -O3 -o "$B/$exe" "${KF[@]}" "${objs[@]}" "${st[@]}" "${ZX[@]}" -Wl,--error-limit=0 > "$C/$exe.link1" 2>&1; rc=$?
  if [ $rc != 0 ]; then awk '/undefined symbol:/ {print $NF}' "$C/$exe.link1" | sort -u > "$C/$exe.undef"; [ -s "$C/$exe.undef" ] || { printf '%s\tLINK1\t%s\n' "$x" "$(head -c 300 "$C/$exe.link1" | tr '\n' ' ')"; return 1; }
    # functions of Mathlib that no text here compiles: data gets a dummy, a function stops the program with its name
    awk 'NR == FNR { u[$1] = 1; next } /^(extern )?(LEAN_EXPORT )?(lean_object\*|uint8_t|uint16_t|uint32_t|uint64_t|size_t|double) l[p]?_[A-Za-z0-9_]+(;|\()/ { x = $0; f = (x ~ /\(/); sub(/^(extern )?(LEAN_EXPORT )?[a-z0-9_]+\*? /, "", x); sub(/[;(].*/, "", x); if (x in u) { if (f) fn[x] = 1; else da[x] = 1 } } END { for (x in u) print (x in da ? "data" : "func"), x }' "$C/$exe.undef" "${cs[@]}" | sort > "$C/$exe.undef2"
    { echo '#include <lean/lean.h>'; awk '$1 == "data" {print "LEAN_EXPORT lean_object* " $2 " = (lean_object*)1;"} $1 == "func" {print "LEAN_EXPORT lean_object* " $2 "(void) { lean_internal_panic(\"library function not compiled: " $2 "\"); }"}' "$C/$exe.undef2"; } > "$C/$exe.stub2.c"; "$T/bin/leanc" "$CM" -c -O2 -o "$C/$exe.stub2.o" "$C/$exe.stub2.c" || return 1; st+=("$C/$exe.stub2.o")
    "$T/bin/leanc" -O3 -o "$B/$exe" "${KF[@]}" "${objs[@]}" "${st[@]}" "${ZX[@]}" -Wl,--error-limit=0 > "$C/$exe.link2" 2>&1 || { printf '%s\tLINK2\t%s\n' "$x" "$(head -c 300 "$C/$exe.link2" | tr '\n' ' ')"; return 1; }; fi
  mkdir -p "$W/bin"; ln -sfn "../b/$x/$exe" "$W/bin/$x"; h=$(sha256sum "$B/$exe" | cut -c1-64); k=$(awk -F'\t' -v x="$x" -v c="$KC" '$1 == x {print $c}' "$W/KEPT.tsv"); [ "$h" = "$k" ] && q=SAME_BYTES || q=OTHER_BYTES
  printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$x" "$q" "$(stat -c %s "$B/$exe")" "$h" "${k:--}" "$exe"; }; export -f one_link
link() { for o in $(cut -f1 fast/OBJECTS); do [ -s "c/$o.o" ] || { echo "STOP: c/$o.o is missing, stage fast makes it"; exit 6; }; done; names | xargs -r -P 12 -I{} bash -c 'one_link {}' > RESULT.tsv; sort -o RESULT.tsv RESULT.tsv; cut -f1,2 RESULT.tsv; say "programs with the same bytes: $(grep -c SAME_BYTES RESULT.tsv) of $(names | wc -l)"; }

for s in "$@"; do case $s in fast|lib|comp|link) say "stage $s"; $s;; *) echo "no stage $s"; exit 2;; esac; done; echo "ALLDONE $(date -u +%T)"
