#!/bin/bash
# bash make.sh MODULE OUT : writes the Lean text of MODULE (package P55XI) to OUT/<its path>.lean. The texts of the tubes it compares (packages P55L and P55N) must stand in OUT; when one is missing its name is printed.
exec python3 -I -B "$(dirname "$0")/program/links.py" "$1" "$2"
