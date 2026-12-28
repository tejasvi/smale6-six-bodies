#!/bin/bash
# bash make_many.sh NAMES OUT [LANES]   NAMES: a file with one module name a line. Each item is searched once, however many of its files are asked for; LANES items at the same time (default: one a processor)
set -euo pipefail; export LC_ALL=C; H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"; O=$(cd "$2" && pwd)
awk '{n = $1; if (n == "") next; if (split(n, a, ".") < 4) {print "no such module: " n > "/dev/stderr"; bad = 1; next} i = a[1] "." a[2] "." a[3]; if (n ~ /\.E\./) e[i] = 1; else w[i] = 1} END {for (i in e) print i ".E.Data"; for (i in w) if (!(i in e)) print i ".WM"; exit bad}' "$1" | sort | xargs -r -P "${3:-$(nproc)}" -I{} bash "$H/make.sh" {} "$O"
