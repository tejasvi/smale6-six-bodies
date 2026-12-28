/* fixed_digits.c: the functions of the C library and of the compiler's own library that the search programs call and whose last digits hang on the version of these libraries,
   in one file to be compiled and linked with the programs:   gcc -O2 -march=x86-64-v3 -ffp-contract=off -c fixed_digits.c
   The digits are those of the GNU C Library 2.43 and of gcc 15.2.0, with which the programs ran first.  Origin and license of every part stand in its own file. */
#include "same_digits.c"         /* hypot, cabs, csqrt: written for this release from published formulas */
#include "complex_steps.c"       /* product and quotient of complex numbers: the same */
#include "exp2_arm.c"            /* exp2: Arm Limited, MIT license */
#include "cube_root_glibc.c"     /* cbrt: GNU C Library, LGPL-2.1-or-later */
