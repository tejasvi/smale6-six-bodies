#!/bin/bash
# bash make.sh MODULE OUT            writes the Lean text of MODULE (E1FLD.D.. or E1FLJ.T..) into the folder OUT
# bash make.sh --all OUT PROCESSES   writes all 214,810 files
# The certificates (texts of the package GCPL) are looked for at OUT/GCPL/<name>.lean, then in data/certificates/GCPL.
set -eu
python3 -I -B "$(dirname "$0")/program/make.py" "$@"
