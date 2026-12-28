#!/bin/bash
# build_oracle.sh OUT: builds the native check program out of the C code that Lean 4.35.0 wrote for its own checkers (oracle_c/); needs `leanc` of that Lean release in PATH; about a minute
set -eu; H=$(cd "$(dirname "$0")" && pwd); leanc -O2 "$H"/oracle_c/*.c -o "$1.part" && mv "$1.part" "$1"
