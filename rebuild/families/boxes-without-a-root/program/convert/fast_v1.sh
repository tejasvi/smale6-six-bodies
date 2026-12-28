#!/bin/bash
for F in "$@"; do n=0; for f in $F/S0EAB/*.lean; do x=$(basename $f .lean); [ -s $F/ol/S0EAB/$x.olean ] && continue; grep -q "^import S0EZ.RunV1$" $f && continue; grep -q ":= S0EQ\.runL'\? g" $f || continue
  awk '/^import S0EQ\.RunV1$/ {print; print "import S0EZ.RunV1"; next} /^theorem [LN][0-9]/ {sub(/:= S0EQ\.runL /, ":= S0EZ.runL "); sub(/:= S0EQ\.runL\x27 /, ":= S0EZ.runL\x27 ")} {print}' $f > $f.new && mv $f.new $f && n=$((n+1)); done; echo "$F changed $n of $(ls $F/S0EAB | wc -l)"; done
