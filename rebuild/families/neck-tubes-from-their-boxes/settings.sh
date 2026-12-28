# settings.sh (read by make.sh and make_all.sh): the surroundings that give the last digits of a form; needs OUT-of-the-way folder $T for the compiled kernel
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
if [ -z "${PK2K:-}" ]; then "${CC:-gcc}" -O3 -march=x86-64-v3 -ffp-contract=off -shared -fPIC -o "$T/pk2k_v3.so" "$H/program/pk2k_v3.c" -lm; export PK2K="$T/pk2k_v3.so"; fi
# abs of a complex number, hypot, square and cube roots have other last digits in C libraries older than glibc 2.43: same_digits.c computes them as that one does, and stands in front of the library for python only
SAME=""; if "${CC:-gcc}" -O2 -march=x86-64 -mtune=generic -ffp-contract=off -fPIC -shared -o "$T/same_digits.so" "$H/program/same_digits.c" -lm; then SAME="$T/same_digits.so"; else echo "no C compiler for same_digits.c: with a C library older than glibc 2.43 some files get other last digits" >&2; fi
form() {
  unset OPENBLAS_CORETYPE OPENBLAS_L2_SIZE NPY_DISABLE_CPU_FEATURES
  case "$1" in
    amd512) export OPENBLAS_CORETYPE=SkylakeX;;
    intel512) export OPENBLAS_CORETYPE=SkylakeX OPENBLAS_L2_SIZE=2048;;
    avx2) export OPENBLAS_CORETYPE=Haswell OPENBLAS_L2_SIZE=512 NPY_DISABLE_CPU_FEATURES=X86_V4,AVX512_ICL,AVX512_SPR;;
    *) echo "no such form: $1" >&2; exit 3;;
  esac; }
