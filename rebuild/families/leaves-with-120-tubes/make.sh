#!/bin/bash
# bash make.sh MODULE OUT      the Lean text of MODULE at OUT/<its path>.lean
# bash make.sh all OUT LANES   all texts
exec python3 -I -B "$(dirname "$0")/program/make.py" "$@"
