#!/bin/bash
# bash make_many.sh NAMES OUT [LANES]     the texts of all modules in the file NAMES (one name a line), with LANES processes; the same as the list mode of make.sh
set -eu
exec bash "$(dirname "$0")/make.sh" --all "$1" "$2" "${3:-1}"
