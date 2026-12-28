#!/bin/bash
# bash make.sh MODULE OUT           the Lean text of MODULE at OUT/<its path>.lean, and the other texts of its block beside it
# bash make.sh @LIST OUT [LANES]    the modules named in the file LIST (one name a line), and no others
# bash make.sh all OUT [LANES]      every text
set -eu; H=$(cd "$(dirname "$0")" && pwd); case "$1" in @*) W=@$(readlink -f "${1#@}");; *) W=$1;; esac; exec python3 -I -B "$H/program/write.py" "$H/data" "$W" "$2" "${3:-1}"
