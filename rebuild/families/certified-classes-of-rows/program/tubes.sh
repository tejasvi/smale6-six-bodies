# read by make.sh and make_many.sh: finds or compiles the helper for the output folder $2 (OUT) and leaves its name in t
t=${TUBES:-$2/.tools/tubes}
if [ "$t" != python ] && [ ! -x "$t" ]; then
  mkdir -p "$(dirname "$t")"
  if "${CXX:-g++}" -O2 -std=c++17 -ffp-contract=off -o "$t.new$$" "$here/program/tubes.cpp" 2> /dev/null; then mv "$t.new$$" "$t"; else t=python; fi
fi
