#!/bin/bash
# bash make.sh MODULE OUT : writes the Lean text of MODULE to OUT/<its path>.lean
set -eu
cd "$(dirname "$0")"
case "$2" in /*) o=$2 ;; *) o=$OLDPWD/$2 ;; esac
exec python3 -I -B program/write.py "$1" "$o"
