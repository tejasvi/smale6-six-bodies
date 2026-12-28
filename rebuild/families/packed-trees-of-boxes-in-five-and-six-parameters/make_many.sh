#!/bin/bash
# bash make_many.sh NAMES OUT [LANES]     writes the Lean texts of all modules named in the file NAMES (one name a line) to OUT, with LANES processes
# Every text is compared with its published SHA-256 (data/sums.tsv.xz); end code 3 = a text differs. Needs python3 (3.8 or later) and nothing else.
set -eu
here=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"
exec python3 -I -B "$here/program/write_list.py" "$1" "$2" "${3:-1}"
