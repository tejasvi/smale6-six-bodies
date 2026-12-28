#!/bin/bash
# put_planners.sh LIB LANES [WORK] : builds the planners of cell 40 and lays them, with the small shell texts that start them, into LIB, so that the commands of the cell find them while Lean compiles. One call for the steps 1 and 2 of the README.
#   LIB    the folder with the compiled files of the library, a folder of LEAN_PATH (for instance OUT/lib); the modules of planners/NEEDED_LIBRARY.tsv must be compiled there. Starters go to LIB/PACKAGE/name.bin, the programs beside them
#   LANES  processes side by side (40: some eight minutes and 35 GB of memory)
#   WORK   a folder for the building, some 10 GB (default: LIB.planners, beside LIB); planners that stand there from an earlier call are not built again. Nothing needs it afterwards
#   Environment: LEAN_HOME (Lean 4.35.0; default: what "lean --print-prefix" says), MATHLIB_PACKAGES (the folder .lake/packages of the compiled Mathlib). g++ and ld are needed too
# Where a starter chart.. has several forms, all are laid, as NAME.FORM.sh, and NAME.bin calls them one after the other until one gives a plan without an open part (starters/one_after_the_other.sh; NAME.forms: their order, the one that was used for most files first, last column of starters/STARTERS.tsv). Of the starters planner.. one form is laid: the first line, for plannerU4 the second, which writes the letter [ as the commands of U4 want it. hgpU2x, an older version of hgpU2, is built and not laid: no form asks for it.
# A planner that was not built, or a program that a starter asks for and that is not there, stops the script with its name, and nothing is laid. Code 0 and a last line with the counts when everything lies there.
set -u; export LC_ALL=C; [ $# -ge 2 ] && [ -d "$1" ] || { sed -n '2,8p' "$0"; exit 2; }
H=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd); L=$(cd "$1" && pwd); N=$2; W=${3:-$L.planners}; stop() { echo "put_planners.sh: STOP: $*" >&2; exit 1; }
case "$L$W" in *[[:space:]]*) stop "a path with a space: $L, $W (the script that builds the planners can not read it)";; esac
export LEAN_HOME=${LEAN_HOME:-$(lean --print-prefix)} LIBRARY=$L; [ -x "$LEAN_HOME/bin/leanc" ] || stop "no Lean in LEAN_HOME ($LEAN_HOME)"; [ -d "${MATHLIB_PACKAGES:-}" ] || stop "MATHLIB_PACKAGES has to name the folder .lake/packages of the compiled Mathlib"
MATHLIB_PACKAGES=$(cd "$MATHLIB_PACKAGES" && pwd) || exit 1; export MATHLIB_PACKAGES       # a full path: the building goes on in another folder
while IFS=$'\t' read -r x _; do [ -s "$H/../$x" ] || stop "$x is not here. Some of the sources lie outside of this folder: \`python3 rebuild.py fetch families/$(basename "${H%/program}")\`, called in the folder rebuild, brings them"; done < <(grep '^program/' "$H/../DATA.tsv")
mkdir -p "$W" && W=$(cd "$W" && pwd) || exit 1; [ -s "$W/build_planners.sh" ] && [ -s "$W/fast/chains.inc" ] || cp -r "$H/planners/." "$W/" || stop "no copy of the sources in $W"
mapfile -t ALL < <(awk -F'\t' '!/^#/ && NF {print $1}' "$H/planners/KEPT.tsv"); lack() { for x in "${ALL[@]}"; do [ -x "$W/bin/$x" ] || echo "$x"; done; }
if [ -n "$(lack)" ]; then
  echo "building ${#ALL[@]} planners in $W with $N processes, the log is $W/build.log"; bash "$W/build_planners.sh" "$W" "$N" fast lib comp link > "$W/build.log" 2>&1 || { grep -h STOP "$W/build.log" >&2; stop "the building ended early, see $W/build.log"; }
  [ -z "$(lack)" ] || stop "not built: $(lack | tr '\n' ' '), see $W/build.log and $W/RESULT.tsv"
fi

# what goes where: source TAB place below LIB; first everything is looked up, then laid
D=$W/what_goes_where.tsv; : > "$D"
while IFS=$'\t' read -r name form progs k; do p=${name%/*}; b=${name##*/}; b=${b%.bin}      # k = 0: this form alone lies under the name; 1, 2, ..: its place among several
  if [ "$form" = "the program itself" ]; then printf '%s\t%s\n' "$W/bin/$progs" "$name" >> "$D"; continue; fi
  s=$H/starters/$b/$form; [ -s "$s" ] || stop "no starter $s"; if [ "$k" = 0 ]; then printf '%s\t%s\n' "$s" "$name" >> "$D"; else printf '%s\t%s\n' "$s" "$p/$b.$form" >> "$D"; if [ "$k" = 1 ]; then printf '%s\t%s\n' "$H/starters/one_after_the_other.sh" "$name" >> "$D"; mkdir -p "$W/forms/$p"; : > "$W/forms/$p/$b.forms"; printf '%s\t%s\n' "$W/forms/$p/$b.forms" "$p/$b.forms" >> "$D"; fi; echo "$b.$form" >> "$W/forms/$p/$b.forms"; fi; asked=" "
  while read -r r; do x=${r##*/}; for k in "${ALL[@]}"; do if [ "$k" = "$x" ]; then asked="$asked$x "; r=$(realpath -m --relative-to=/ "/$p/$r"); printf '%s\t%s\n' "$W/bin/$x" "$r" >> "$D"; break; fi; done; done < <(grep -o -E '(\$d|\))"?/[A-Za-z0-9_./]+' "$s" | sed 's/^[^/]*\///' | sort -u)
  for x in $progs; do case "$asked" in *" $x "*) ;; *) stop "$name ($form) should start $x, and its text does not name it";; esac; done
done < <(awk -F'\t' '!/^#/ && NF >= 5 {v = $5 ~ /^[0-9]+$/ ? $5 + 0 : -1; if ($1 == "SCLU/plannerU4.bin" && $2 == "0022c0cc.sh") v = 1; if (!($1 in n)) o[++m] = $1; i = ++n[$1]; while (i > 1 && val[$1, i - 1] < v) {val[$1, i] = val[$1, i - 1]; f[$1, i] = f[$1, i - 1]; i--}; val[$1, i] = v; f[$1, i] = $2 "\t" $3} END {for (i = 1; i <= m; i++) {x = o[i]; if (n[x] == 1 || x !~ /\/chart/) print x "\t" f[x, 1] "\t0"; else for (j = 1; j <= n[x]; j++) print x "\t" f[x, j] "\t" j}}' "$H/starters/STARTERS.tsv")
sort -u -o "$D" "$D"; bad=$(cut -f2 "$D" | sort | uniq -d | head -n 3 | tr '\n' ' '); [ -z "$bad" ] || stop "two sources for one place: $bad"
while IFS=$'\t' read -r s r; do [ -s "$s" ] || stop "$r: no $s"; done < "$D"
while IFS=$'\t' read -r s r; do mkdir -p "$L/${r%/*}" && cp -L "$s" "$L/$r.new.$$" && chmod 755 "$L/$r.new.$$" && mv -f "$L/$r.new.$$" "$L/$r" || stop "$L/$r could not be written"; done < "$D"
same=$(cut -f2 "$W/RESULT.tsv" | grep -c SAME_BYTES); other=$(awk -F'\t' '$2 == "OTHER_BYTES" {n++} END {print n + 0}' "$W/RESULT.tsv")
echo "put_planners.sh: $(cut -f1 "$D" | grep -c '/starters/') starters and $(cut -f1 "$D" | grep -v '[.]forms$' | grep -vc '/starters/') programs laid into $L; $same of ${#ALL[@]} planners have the third sum of planners/KEPT.tsv$([ "$other" = 0 ] || echo " (the other $other: g++ 15.2.0 gives that sum, another version other bytes and the same answers)")"
