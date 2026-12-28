#!/bin/bash
# bash make_many.sh NAMES OUT       the modules named in the file NAMES (one name a line), and no others; as many blocks side by side as there are processors, one for every 2 GB of free memory
set -eu; L=$(readlink -f "$1"); mkdir -p "$2"; O=$(readlink -f "$2"); N=$(env -u OMP_NUM_THREADS nproc); M=$(awk '/^MemAvailable/{print int($2 / 2000000)}' /proc/meminfo); [ "$M" -ge "$N" ] || N=$M; [ "$N" -ge 1 ] || N=1
exec bash "$(dirname "$(readlink -f "$0")")/make.sh" "@$L" "$O" "$N"
