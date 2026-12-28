#!/bin/bash
# make.sh MODULE OUT : the Lean text of MODULE, written to OUT/<path of the module>.lean (needs python3, version 3.9 or later, nothing else)
set -eu; exec python3 -I -B "$(dirname "$0")/program/write_text.py" "$@"
