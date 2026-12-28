#!/bin/bash
# bash make.sh MODULE OUT        writes the Lean text of MODULE to OUT/<its path>.lean
# bash make.sh all OUT [LANES]   writes all 58,830 texts (7.4 GB)
set -e
D=$(cd "$(dirname "$0")" && pwd)
exec python3 -I -B "$D/program/print_texts.py" "$D/data" "$@"
