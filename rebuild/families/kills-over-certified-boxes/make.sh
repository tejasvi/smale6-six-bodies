#!/bin/bash
# bash make.sh MODULE OUT        the Lean text of MODULE = HDP1.KD.KS.<root>.M<k>.. or HDP1.KD.K.<root>.M<k>.. at OUT/<its path>.lean, with the other files of the same number k
#                                wanted: the text FLW494.KS.<root>.M<k> or FLW494.K.<root>.M<k> at OUT/FLW494/.. (another folder of this package writes it: INPUTS.tsv)
# bash make.sh all OUT [LANES]   every number whose FLW494 text stands below OUT
# bash make_many.sh NAMES OUT [LANES]   the modules named in the file NAMES, one a line
# Needs python 3 (3.9 or later) and zstd, no other package.
set -euo pipefail; [ $# -ge 2 ] || { grep '^# bash' "$0" >&2; exit 2; }
if [ "$1" = --many ]; then [ $# -ge 3 ] || exit 2; mkdir -p "$3"; set -- "$1" "$(readlink -f "$2")" "$(readlink -f "$3")" "${@:4}"; else mkdir -p "$2"; set -- "$1" "$(readlink -f "$2")" "${@:3}"; fi
cd "$(dirname "$(readlink -f "$0")")"
T=${TMPDIR:-/tmp}/kills_groups_$(sha256sum data/groups.tsv.zst | cut -c1-16)_$(id -u).tsv; [ -s "$T" ] || { zstd -dcq data/groups.tsv.zst > "$T.$$" && mv "$T.$$" "$T"; }; export KILL_GROUPS=$T
if [ "$1" = all ]; then n=${3:-1}; seq 0 $((n - 1)) | xargs -P "$n" -I{} python3 -I -B program/kills.py all "$2" {} "$n"
elif [ "$1" = --many ]; then n=${4:-$(nproc)}; seq 0 $((n - 1)) | xargs -P "$n" -I{} python3 -I -B program/kills.py many "$2" "$3" {} "$n" || exit 1
else python3 -I -B program/kills.py "$1" "$2"; fi
