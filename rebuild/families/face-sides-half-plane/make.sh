#!/bin/bash
# bash make.sh MODULE OUT      writes the Lean text of MODULE to OUT/<path of the module>.lean
# bash make.sh --side C1F36T0291A OUT      all files of one side;   --all OUT LANES      everything;   --names      the list of the modules
# needs python3 with numpy and a C compiler (cc); see README.md
set -eu
exec "${PYTHON:-python3}" -I -B "$(dirname "$0")/program/face_sides.py" "$@"
