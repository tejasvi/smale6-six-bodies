#!/bin/bash
# bash make.sh MODULE OUT : writes OUT/<path of MODULE>.lean; bash make.sh all OUT : writes all files (README.md)
exec python3 -I -B "$(dirname "$0")/program/fill.py" "$(dirname "$0")/data" "$1" "$2"
