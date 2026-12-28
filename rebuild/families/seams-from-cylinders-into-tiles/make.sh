#!/bin/bash
# make.sh MODULE OUT: writes the Lean text of MODULE below OUT. Reads only this folder. Needs zstd, and python3 with numpy.
set -eu -o pipefail
H=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd); M=$1; mkdir -p "$2"; O=$(cd "$2" && pwd); W=$(mktemp -d "$O/.part.XXXXXX"); P=${M//.//}.lean
IFS=. read -r _ kind seam last <<< "$M"
if [ "$kind" = PSeamI ] && [ -s "$H/data/seams/$seam.json.zst" ] && [[ $last =~ ^[FTG][0-9]+$ ]]; then
  "${PYTHON:-python3}" -I -B "$H/program/make_certificates.py" "$M" "$W"
else
  zstd -dcq --long=27 "$H/data/texts.tar.zst" | tar -C "$W" -xf - "$P"
fi
[ -s "$W/$P" ] || { echo "nothing written for $M" >&2; exit 2; }
# every text is finished before it goes to its place, in one step, so that several calls may write into the same OUT
(cd "$W" && find . -type f -print0) | while IFS= read -r -d '' f; do mkdir -p "$O/$(dirname "$f")"; mv -f "$W/$f" "$O/$f"; done
find "$W" -depth -type d -exec rmdir {} +
