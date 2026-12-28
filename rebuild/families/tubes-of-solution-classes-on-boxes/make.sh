#!/bin/bash
# make.sh MODULE OUT : writes the two Lean texts of the record of MODULE (L.. and B..) to OUT/PTMCore1/N3PDL/Box/ ; needs python3 (3.9 or later) and a C++17 compiler (CXX, default g++)
# many files at once:  python3 -B program/records.py -l NAMES OUT PROCESSES
[ $# -lt 2 ] || case "$2" in /*|-) ;; *) set -- "$1" "$PWD/$2" "${@:3}";; esac          # OUT as seen from where you call
set -eu
cd "$(dirname "$(readlink -f "$0")")"
exec python3 -B program/records.py "$1" "$2"
