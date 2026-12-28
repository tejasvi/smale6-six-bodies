# digits.sh, read by make.sh: C libraries before glibc 2.43 round hypot, and with it the absolute value of a complex number, in another way in one number of ten.
# Where this is so, same_digits.c is compiled into the folder $W and laid in front of the library (LD_PRELOAD). Without a C compiler the texts are written all the same,
# but some last digits differ from the published sums; make.sh says so and ends with code 3.
WHY=
say() { WHY="$WHY   - $1"$'\n'; }
# solve, inv, least squares and small products in a fixed order of operations, the same on every processor (same_numbers.py finds the library in SAME_LIB)
CC=; for c in cc gcc clang; do if command -v $c > /dev/null; then CC=$c; break; fi; done
if [ -n "$CC" ] && $CC -O2 -ffp-contract=off -fPIC -shared -o "$W/same_numbers.so" "$H/program/fixed_linear_v5.c" "$H/program/fixed_fit.c" -lm; then export SAME_LIB="$W/same_numbers.so"
elif ! grep -q -m 1 avx512f /proc/cpuinfo 2> /dev/null; then export OPENBLAS_CORETYPE=Haswell; say 'this processor has no AVX-512, and no working C compiler (cc, gcc, clang) was found to do without it'; fi
if [ "$(python3 -I -B "$H/program/digits_probe.py")" != same ]; then
  for c in cc gcc clang; do command -v $c > /dev/null && $c -O2 -ffp-contract=off -fPIC -shared -o "$W/same_digits.so" "$H/program/same_digits.c" -lm && break; done || true
  if [ -s "$W/same_digits.so" ] && [ "$(LD_PRELOAD="$W/same_digits.so" python3 -I -B "$H/program/digits_probe.py")" = same ]; then export LD_PRELOAD="$W/same_digits.so"
  else say 'the C library of this system rounds hypot in another way than glibc 2.43, and no C compiler (cc, gcc, clang) was found to cure it'; fi
fi
late() { [ -n "$WHY" ] || exit 0; printf 'make.sh: the text is written, but some last digits can differ from the published sums:\n%s' "$WHY" >&2; exit 3; }
