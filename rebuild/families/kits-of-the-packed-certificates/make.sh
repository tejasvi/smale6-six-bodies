#!/bin/bash
# bash make.sh MODULE OUT        the Lean text of MODULE at OUT/<its path>.lean
# bash make.sh all OUT [LANES]   all texts
cd "$(dirname "${BASH_SOURCE[0]}")" 2>/dev/null || exit 1
case "$2" in /*) o=$2;; *) o=$OLDPWD/$2;; esac
exec python3 -I -B program/print_texts.py "$1" "$o" ${3:+"$3"}
