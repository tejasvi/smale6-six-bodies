# compiles the four C files once, for this machine; two calls at the same time do no harm.  -ffp-contract=off: no step may be fused that is not written so
set -eu
k=program/kit; c=${CC:-cc}
for f in pk2k_v1 product fixed_solve equations; do
  [ -s $k/$f.so ] && continue
  command -v "$c" > /dev/null || { echo "a C compiler is needed at the first call: install one as cc, or name it: CC=clang bash make.sh .." >&2; exit 3; }
  t=$k/$f.$$.so
  "$c" -O3 -march=native -ffp-contract=off -shared -fPIC -o $t $k/$f.c -lm 2> /dev/null || "$c" -O2 -ffp-contract=off -shared -fPIC -o $t $k/$f.c -lm || { echo "$k/$f.c could not be compiled with $c" >&2; exit 3; }
  mv -f $t $k/$f.so
done
