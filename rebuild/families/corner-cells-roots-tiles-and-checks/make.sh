#!/bin/bash
# bash make.sh MODULE OUT : writes OUT/<path of MODULE>.lean; bash make.sh all OUT : writes all files; bash make.sh all OUT GROUP .. : one group, for example GBQ1E1C.C5.Rt (README.md)
exec python3 -I -B "$(dirname "$0")/program/fill.py" "$(dirname "$0")/data" "$@"
