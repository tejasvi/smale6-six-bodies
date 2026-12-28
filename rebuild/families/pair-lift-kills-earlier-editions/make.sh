#!/bin/bash
# make.sh MODULE OUT : writes the Lean text of MODULE below OUT, and the other modules of the same job beside it.
#   needs python3 (or PYTHON=..) with numpy, mpmath, sympy and python-flint, gcc with GMP, zstd
#   the texts of the pair certificates (MixPairCert/pk../K....lean and the bundles MixPairCert/pk..B/DB_....lean, both written by the folder pair-certificates) are looked for below
#   CERTS (one folder, or several with a colon between), then below OUT itself, then in data/sample-certificates
#   KIT=folder   : where the program is laid down and compiled, once for many calls, also at the same time; without it a new place below OUT
#   POOL=16      : sixteen processes share the search of one large lift, where its edition can do that; the texts do not depend on it
set -u; F=$(cd "$(dirname "$0")" && pwd); [ $# = 2 ] || { echo "make.sh MODULE OUT"; exit 2; }; mkdir -p "$2" || exit 2; O=$(cd "$2" && pwd); K=${KIT:-$O/.kit}
W=$("${PYTHON:-python3}" -c "import numpy, mpmath, sympy, flint" 2>&1) || { echo "${PYTHON:-python3}: ${W##*$'\n'}; it needs numpy, mpmath, sympy and python-flint (another Python: PYTHON=..)"; exit 4; }
mkdir -p "$(dirname "$K")" || exit 2; K=$(cd "$(dirname "$K")" && pwd)/$(basename "$K")
if [ ! -e "$K/.laid" ]; then N="$K.new.$$"; mkdir "$N" && cp -r "$F/program/." "$N/" && grep -r -l -F '@KIT@' "$N" | while read -r f; do case $f in *.md|*/write_job.py) continue;; esac; sed "s#@KIT@#$K#g" "$f" > "$f.new" && mv "$f.new" "$f"; done
  bash "$N/build.sh" "$N/c" "$N" || exit 5; : > "$N/.laid"
  mv -T "$N" "$K" 2>/dev/null || { [ -e "$K/.laid" ] && mv "$N" "$K/.second.$$"; } || { echo "KIT=$K is there, but it is no laid down program"; exit 5; }; fi
exec "${PYTHON:-python3}" "$K/make_job.py" "$1" "$O" "$K" "$F/data" "${CERTS:+$CERTS:}$O:$F/data/sample-certificates"
