#!/bin/bash
# bash faster.sh      optional: compiles the two C sources for long products beside the Python module that uses them; make.sh then takes them. Same integers, some ten times faster. Without this step everything is computed in Python.
set -eu; cd "$(dirname "$0")/program/lib/part16/k1kit_v7/fast5"
for p in tmfast_v3:tmfast_core_v3 tmgen_v2:tmgen_core_v2; do ${CC:-cc} -O3 ${MARCH:--march=x86-64-v3} -shared -fPIC -o "${p##*:}.so" "${p%%:*}.c"; done; ls -l ./*.so
