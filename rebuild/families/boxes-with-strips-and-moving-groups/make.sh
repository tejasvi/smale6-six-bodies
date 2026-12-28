#!/bin/bash
# bash make.sh MODULE OUT          writes the Lean text of MODULE to OUT/MODULE.lean (other texts of the same tile may stand there too)
# bash make.sh --tile NAME OUT     writes all texts of one of the 33 tiles, on all processors (or WORKERS=8 bash make.sh ..)
# bash make.sh --names             prints the names of all modules
set -eu
export MPMATH_NOGMPY=1; P="$(cd "$(dirname "$0")" && pwd)/program"
case "${1:-}" in --names) python3 -B "$P/write_strips.py" --names; exec python3 -B "$P/write_groups.py" --names;; --*) n="${2:-}";; *) n="${1:-}";; esac
case "$n" in T1S_*) w=write_strips.py;; *) w=write_groups.py;; esac
exec python3 -B "$P/$w" "$@"
