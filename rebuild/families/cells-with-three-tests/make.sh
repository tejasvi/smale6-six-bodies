#!/bin/bash
# bash make.sh MODULE OUT       writes OUT/<path of MODULE>.lean; the text that MODULE imports from another folder (INPUTS.tsv) must lie in OUT
# bash make.sh all OUT [LANES] | --list FILE OUT [LANES] | --sums OUT [LANES] | --names      see program/texts.py
[ "${1:-}" = all ] && { shift; set -- --all "$@"; }
exec "${PYTHON:-python3}" -I -B "$(dirname "$0")/program/texts.py" "$@"
