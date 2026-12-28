#!/bin/bash
# bash make_many.sh NAMES OUT [LANES]: many modules in one call; the tables are read once and not for each module; NAMES = a file with one module name a line, or the word all; LANES = number of processes
set -eu
[ $# -ge 2 ] || { sed -n 2p "$0"; exit 2; }
case "$1" in all|ALL) n=ALL;; *) n=@$(readlink -f "$1");; esac
exec bash "$(dirname "$(readlink -f "$0")")/make.sh" "$n" "$2" "${3:-1}"
