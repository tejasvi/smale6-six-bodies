#!/bin/bash
# make_many.sh NAMES OUT : the same for a file with one module name a line, as many runs side by side as there are processors
[ $# -lt 2 ] || { n=$1; o=$2; case "$n" in /*|-) ;; *) n=$PWD/$n;; esac; case "$o" in /*|-) ;; *) o=$PWD/$o;; esac; set -- "$n" "$o" "${@:3}"; }          # both as seen from where you call
cd "$(dirname "${BASH_SOURCE[0]}")" && exec "${PYTHON:-python3}" -B program/make_texts.py "$2" "@$1" --jobs "${JOBS:-$(nproc)}"
