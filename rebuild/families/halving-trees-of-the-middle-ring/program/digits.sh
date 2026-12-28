# digits.sh, read by make.sh: C libraries before glibc 2.43 round hypot, and with it the absolute value of a complex number, in another way in one number of ten.
# Where this is so, same_digits.c is compiled into the folder $W and laid in front of the library (LD_PRELOAD). Without a C compiler the texts are written all the same,
# but some last digits differ from the published sums; make.sh says so and ends with code 3.
WHY=
say() { WHY="$WHY   - $1"$'\n'; }
if [ "$(python3 -I -B "$H/program/digits_probe.py")" != same ]; then
  for c in cc gcc clang; do command -v $c > /dev/null && $c -O2 -ffp-contract=off -fPIC -shared -o "$W/same_digits.so" "$H/program/same_digits.c" -lm && break; done || true
  if [ -s "$W/same_digits.so" ] && [ "$(LD_PRELOAD="$W/same_digits.so" python3 -I -B "$H/program/digits_probe.py")" = same ]; then export LD_PRELOAD="$W/same_digits.so"
  else say 'the C library of this system rounds hypot in another way than glibc 2.43, and no C compiler (cc, gcc, clang) was found to cure it'; fi
fi
late() { [ -n "$WHY" ] || exit 0; printf 'make.sh: the text is written, but some last digits can differ from the published sums:\n%s' "$WHY" >&2; exit 3; }
