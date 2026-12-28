#!/bin/bash
# bash make_many.sh NAMES OUT [PROCESSES]      all modules named in the file NAMES (one a line), on all processors or with PROCESSES of them
set -eu -o pipefail
n=$(readlink -f "$1"); mkdir -p "$2"; out=$(cd "$2" && pwd); cd "$(dirname "$0")"; export out; python3 -I -B program/write.py -build "$out/.build"
xargs -r -a "$n" -d '\n' -P "${3:-$(nproc)}" -n 40 bash -c 'l=$(mktemp "$out/.lot.XXXXXX"); printf "%s\n" "$@" > "$l"; python3 -I -B program/write.py "@$l" "$out"; c=$?; unlink "$l"; [ $c = 0 ] || exit 255' _
