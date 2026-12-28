# compiles certificate.cpp once; two calls at the same time do no harm
set -eu
p=program/certificate; c=${CXX:-g++}
[ -s $p ] && exit 0
command -v "$c" > /dev/null || { echo "a C++ compiler with the library quadmath is needed at the first call: install g++, or name it: CXX=.. bash make.sh .." >&2; exit 3; }
f="-O3 -std=c++17 -ffp-contract=off -Wno-psabi"
"$c" $f -march=native -o $p.$$ $p.cpp -lquadmath 2> /dev/null || "$c" $f -o $p.$$ $p.cpp -lquadmath || { echo "$p.cpp could not be compiled with $c" >&2; exit 3; }
mv -f $p.$$ $p
