#!/bin/bash
# bash make_many.sh NAMES OUT [LANES]   writes the modules named in the file NAMES, one a line (LANES not given: one a processor); the texts of FLW494 have to stand below OUT; a name that the table does not know is said, and the end code is 1
exec bash "$(dirname "$(readlink -f "$0")")/make.sh" --many "$@"
