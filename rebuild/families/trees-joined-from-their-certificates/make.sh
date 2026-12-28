#!/bin/bash
# bash make.sh MODULE OUT   writes the Lean text of MODULE, and the other joining files of its tree, into OUT
#                           (the certificate files of the tree, for example AnnHkL1r0_0.lean, AnnHkL1r0_1.lean, .., have to stand in OUT; for the example tree they need not)
# bash make.sh --all OUT    the same for all trees whose certificate files stand in OUT
set -eu
python3 -I -B "$(dirname "$0")/program/join.py" "$1" "$2"
