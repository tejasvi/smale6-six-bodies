#!/bin/bash
# bash make.sh NAME OUT : the Lean text of the file NAME (C1T.<set>.M<n>, C1T.<set>.P<n>_<part>, C1L.<set>.B<branch>_<n>) at OUT/<its path>.lean; for C1T.<set> or C1L.<set> all files of the set
exec python3 -I -B "$(dirname "$0")/program/run.py" "$1" "$2"
