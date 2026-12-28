#!/bin/bash
# make.sh MODULE OUT: writes the Lean text of MODULE, and the other texts of the same piece, below OUT. Reads only this folder. Needs python3 and zstd.
set -eu -o pipefail
H=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd); M=$1; mkdir -p "$2"; O=$(cd "$2" && pwd); W=$(mktemp -d "$O/.part.XXXXXX")
"${PYTHON:-python3}" -I -B "$H/program/make_certificates.py" "$M" "$W"
[ -s "$W/$M.lean" ] || { echo "nothing written for $M" >&2; exit 2; }
# every text is finished before it goes to its place, in one step, so that several calls may write into the same OUT
(cd "$W" && find . -type f -print0) | while IFS= read -r -d '' f; do mkdir -p "$O/$(dirname "$f")"; mv -f "$W/$f" "$O/$f"; done
find "$W" -depth -type d -exec rmdir {} +
