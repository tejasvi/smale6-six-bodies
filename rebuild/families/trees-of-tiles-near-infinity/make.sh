#!/bin/bash
# bash make.sh MODULE OUT          writes the Lean text of MODULE into the folder OUT, under its module path
# bash make.sh all OUT [WORKERS]   writes all files, WORKERS processes side by side
set -eu
H=$(cd "$(dirname "$0")" && pwd)
python3 -I -B -c 'import sys; sys.path.insert(0, sys.argv.pop(1)); import make_file; make_file.main()' "$H/program" "$H/data" "$@"
