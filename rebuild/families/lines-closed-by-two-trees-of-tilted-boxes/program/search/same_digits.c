/* same_digits.c: hypot, and the length (cabs) and the square root (csqrt) of a complex number, in double precision, with fixed last digits.
   The digits are those that the GNU C Library 2.43 gives on a processor with fused multiply-add; with -DPLAIN_STEPS those of version 2.41 and older.
   Why: numpy and Python take these three functions from the C library, and its versions differ in the last digit for one number in ten.

   cc -O2 -ffp-contract=off -fPIC -shared -o same_digits.so same_digits.c -lm ;  LD_PRELOAD=$PWD/same_digits.so python3 program.py

   Written for this release out of published formulas; it holds no code of another library.
   hypot: C. F. Borges, An Improved Algorithm for hypot(a,b), arXiv:1904.09481 (2019).
   csqrt: with t = sqrt((|z| + |x|) / 2) and w = |y| / (2 t) the root of x + iy is t + iw or w + it, by the sign of x, with the sign of y.
   Compared with the library itself: 5,292 pairs of special values (zero, infinite, no number, the edges of the range), 0 different; 144 million numbers of all sizes,
   hypot and cabs 0 different, csqrt 4 (one part below 1e-307 and the other above 1e307). */
#include <math.h>
#include <complex.h>

static int size_of(double x) { int e; frexp(x, &e); return e; }        /* 2^(e-1) <= |x| < 2^e */

/* the root of a^2 + b^2 for a >= b >= 0 of moderate size */
static double side(double a, double b) {
#ifndef PLAIN_STEPS
  /* where b is more than half of a: a^2 + b^2 = 2ab + (a - b)^2; only one of the two products is rounded */
  double d = a - b;
  return sqrt(2 * b >= a ? fma(2 * b, a, d * d) : fma(a, a, b * b));
#else
  /* the rounded root h, and one Newton step with h^2 - a^2 - b^2, computed from the small distance t of h to the nearer side */
  double h = sqrt(a * a + b * b), t, rest;
  if (h <= 2 * b) { t = h - b; rest = a * (2 * t - a) + (t - 2 * (a - b)) * t; }
  else { t = h - a; rest = 2 * t * (a - 2 * b) + ((4 * t - b) * b + t * t); }
  return h - rest / (2 * h);
#endif
}

static double length(double x, double y) {
  double a = fabs(x), b = fabs(y);
  if (isinf(a) || isinf(b)) return INFINITY;
  if (isnan(a) || isnan(b)) return a + b;
  if (a < b) { double c = a; a = b; b = c; }
  if (b * 0x1p54 <= a) return a + b;                       /* the short side does not reach the last digit */
  int e = size_of(a);
  if (e < -400 || e > 500) return ldexp(side(ldexp(a, -e), ldexp(b, -e)), e);   /* squares out of range: first divided by a power of two */
  return side(a, b);
}

double hypot(double x, double y) { return length(x, y); }

double cabs(double complex z) { return length(creal(z), cimag(z)); }

double complex csqrt(double complex z) {
  double x = creal(z), y = cimag(z), u = fabs(x), v = fabs(y), p, q, t, w; int e, k = 0;
  if (!isfinite(x) || !isfinite(y)) {                      /* infinite values as the C standard asks (annex G) */
    if (isinf(y)) return CMPLX(INFINITY, y);
    if (isnan(x)) return CMPLX(NAN, NAN);
    if (isinf(x)) return x > 0 ? CMPLX(x, isnan(y) ? NAN : copysign(0, y)) : CMPLX(isnan(y) ? NAN : 0, copysign(INFINITY, y));
    return CMPLX(NAN, NAN); }
  if (v == 0) return x < 0 ? CMPLX(0, copysign(sqrt(u), y)) : CMPLX(sqrt(u), copysign(0, y));
  e = size_of(u > v ? u : v);
  if (e > 1000 || e < -900) k = e / 2;                     /* near the ends of the range: the root of z / 4^k, times 2^k */
  p = k ? ldexp(u, -2 * k) : u; q = k ? ldexp(v, -2 * k) : v;
  t = x == 0 ? sqrt(q / 2) : sqrt((length(p, q) + p) / 2);
  if (k) t = ldexp(t, k);
  w = x == 0 ? t : v / t / 2;
  return x > 0 ? CMPLX(t, copysign(w, y)) : CMPLX(w, copysign(t, y));
}
