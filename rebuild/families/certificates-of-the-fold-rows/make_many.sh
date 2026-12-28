#!/bin/bash
# bash make_many.sh NAMES OUT [PROCESSES]   writes the modules named in the file NAMES, one a line (PROCESSES not given: one a processor); a name the table does not know is said, and the end code is 1
exec bash "$(dirname "$(readlink -f "$0")")/make.sh" --many "$@"
