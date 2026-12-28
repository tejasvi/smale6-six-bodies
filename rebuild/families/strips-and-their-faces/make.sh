#!/bin/bash
# bash make.sh MODULE OUT       writes the Lean text of MODULE to OUT/MODULE.lean
# bash make.sh ALL OUT [LANES]  writes all 24,689 files
set -eu
cd "$(dirname "$0")"
case "$2" in /*) o=$2 ;; *) o=$OLDPWD/$2 ;; esac
exec python3 -I -B program/write_strips.py "$1" "$o" "${@:3}"
