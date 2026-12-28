#!/bin/bash
# make.sh MODULE OUT : the Lean text of MODULE at OUT/<its path>.lean ; MODULE may also be a place (V28M6Y4): then all its files
set -e
cd "$(dirname "${BASH_SOURCE[0]}")"
case "$2" in /*) o="$2" ;; *) o="$OLDPWD/$2" ;; esac
exec python3 -B program/make_files.py "$1" "$o"
