#!/bin/bash
# make.sh MODULE OUT: writes the text of MODULE to OUT and the tables of numbers that Lean reads while it compiles it to OUT/data/f34k/.. . Start Lean inside OUT. Needs bash, awk, sort, tar and zstd.
set -eu -o pipefail
H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"; exec bash "$H/make_many.sh" <(printf '%s\n' "$1") "$2" 1
