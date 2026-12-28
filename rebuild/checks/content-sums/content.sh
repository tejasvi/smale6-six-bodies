#!/bin/bash
# content.sh FILE.olean [FILE.olean ..] : the two sums of compiled Lean files, one line a file: CONTENT <TAB> STATEMENTS. Builds the C++ program at the first call.
set -u
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd); exe=${CONTENT_SUMS:-$here/content_sums}
if [ ! -x "$exe" ]; then
  new=$(mktemp "$exe.XXXXXX") && c++ -O2 -std=c++17 -pthread -o "$new" "$here/program/main.cpp" "$here/program/content_sums.cpp" && chmod 755 "$new" && mv -f "$new" "$exe" || { echo "content.sh: the program cannot be built" >&2; exit 2; }
fi
"$exe" "$@" | awk -F'\t' '$2 == "NOT READ" { print "NOT READ\t" $3; bad = 1; next } { print $2 "\t" $3 } END { exit bad }'
exit "${PIPESTATUS[1]}"
