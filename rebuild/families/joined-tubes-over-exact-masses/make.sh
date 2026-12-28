#!/bin/bash
# bash make.sh MODULE OUT          the Lean text of one module, to OUT/<path of the module>.lean
# bash make.sh all OUT LANES       all 28,280 files (the texts of the tubes, OUT/EQTU/<tube>.lean, have to be there)
set -eu
here=$(cd "$(dirname "$0")" && pwd)
exec python3 -B "$here/program/print_files.py" "$@"
