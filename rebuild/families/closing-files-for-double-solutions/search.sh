#!/bin/bash
# search.sh MODULE OUT     MODULE = a closing file GKM.<group>.<P|J|R><number> of data/closing_files.tsv.zst. The covering of its boxes is searched anew; afterwards
#     OUT/GKM/<group>/<P|J|R><number>.lean         the closing file: the same certificates, the same theorems c<n>, the same statements as ours
#     OUT/GKM/<group>_<P|J|R><number>n*/*.lean     the inner files that it imports (their number and names hang on the search; no name of ours is used twice)
# Needs bash, g++ 13 or later (C++20, OpenMP), python3 (3.13 or later), zstd; reads only this folder. The programs are compiled once into $BUILD (default OUT/.build), one to two minutes. LANES = processes (default: all processors).
set -eu; export LC_ALL=C; H=$(cd "$(dirname "$0")" && pwd); M=${1:?MODULE}; O=${2:?OUT}; mkdir -p "$O"; O=$(cd "$O" && pwd); B=${BUILD:-$O/.build}; K=$B/kit; P=$H/program; mkdir -p "$B"
g=${M#GKM.}; j=${g##*.}; g=${g%.*}; W=$(mktemp -d "$B/w.XXXXXX"); trap 'rm -r "$W"' EXIT
zstd -dcq --long=27 "$H/data/closing_files.tsv.zst" 2> "$W/unpack" | awk -F'\t' -v m="$g.$j" '$1 == m {sub(/^[^\t]*\t/, ""); print; f = 1; next} f {exit}' > "$W/table" || true
[ -s "$W/table" ] || { echo "$M does not stand in the table of closing files" >&2; exit 3; }
if [ ! -e "$K/search.ready" ]; then T=$K.$$   # built aside, into place in one step
  mkdir -p "$T"/lkit/{cpp,py,bin} "$T/tilt" "$T/tz"; cp "$P"/*.py "$T/"; cp "$P"/tz/*.py "$T/tz/"; cp -r "$P/systems" "$T/"; mv "$T/t2sides_v2.py" "$T/conv_p15.py" "$T/lkit/py/"; cp "$P/all101.charts" "$T/lkit/"; cp "$P/sides3/mt101.charts" "$T/tilt/"
  E="-w -std=c++20 -O3 -march=native -fno-math-errno -fno-trapping-math -fopenmp"; g++ -std=c++17 -O2 -ffp-contract=off -o "$T/certmaker" "$P/certmaker.cpp"
  g++ -std=c++17 -O2 -o "$T/lkit/cpp/gk_t2" "$P/tubes.cpp" & g++ $E -I"$P/sides1" -o "$T/lkit/bin/ez7" "$P/sides1/engine_z7.cpp" & g++ $E -I"$P/sides2" -o "$T/sides2" "$P/sides2/engine_vcl.cpp" & g++ $E -I"$P/sides3" -o "$T/tilt/eng50mt" "$P/sides3/eng_sh50.cpp" & wait
  for f in lkit/cpp/gk_t2 lkit/bin/ez7 sides2 tilt/eng50mt; do [ -x "$T/$f" ] || { echo "$f was not compiled" >&2; exit 4; }; done; : > "$T/search.ready"; mv -T "$T" "$K" 2> /dev/null || rm -r "$T"; fi
python3 -I "$K/box_search.py" "$M" "$W/table" "$O" "$K" "$W/w" "${LANES:-$(nproc)}"
