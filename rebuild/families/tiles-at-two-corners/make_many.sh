#!/bin/bash
# make_many.sh NAMES OUT : writes all modules named in the file NAMES, one a line, below OUT ; PYTHON=<another python> as in make.sh ; LANES=<n>: number of processes
exec "${PYTHON:-python3}" -I -B "$(dirname "${BASH_SOURCE[0]}")/program/make.py" many "$1" "$2"
