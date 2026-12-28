#!/bin/bash
# make.sh MODULE OUT            writes the Lean text of MODULE below OUT; needs Python 3.8 or later and nothing else (PYTHON names another one)
# make.sh all OUT [PROCESSES]   writes all 20,297 of them, some 100 with every call of the program
set -eu; here=$(cd "$(dirname "$0")" && pwd); p=${PYTHON:-python3}
if [ "$1" != all ]; then exec "$p" -I -B "$here/program/det_text.py" "$1" "$2"; fi
seq 0 202 | xargs -P "${3:-4}" -I{} "$p" -I -B "$here/program/det_text.py" --table {} "$2"
