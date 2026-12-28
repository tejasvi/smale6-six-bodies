#!/bin/bash
# bash make.sh MODULE OUT          writes the Lean text of MODULE to OUT/MODULE.lean
# bash make.sh PIECES OUT [LANES]  writes all files of program_pieces/ at once
set -eu
cd "$(dirname "$0")"
case "$2" in /*) o=$2 ;; *) o=$OLDPWD/$2 ;; esac
case "$1" in E3UD_*) exec python3 -I -B program/write.py "$1" "$o" ;; *) exec python3 -I -B program_pieces/write_pieces.py "$1" "$o" "${@:3}" ;; esac
