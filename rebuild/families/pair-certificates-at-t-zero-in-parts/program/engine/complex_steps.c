/* complex_steps.c: the product and the quotient of two complex numbers in double precision with fixed last digits, under the two names by which gcc and clang call them.
   Why: every compiler brings its own library with these two functions, and the versions round them in different ways (with or without fused multiply-add).
   Product: (ac - bd) + (ad + bc) i, every step rounded.  Quotient: R. L. Smith, Algorithm 116, Communications of the ACM 5 (1962), 435, with fused steps; a very large or
   very small divisor is brought to the size of 1 by a power of two first.  Infinite values as the C standard asks (annex G).
   Written for this release; it holds no code of another library.  Compile with -ffp-contract=off. */
#include <math.h>
#include <complex.h>

static double unit(double x) { return copysign(isinf(x) ? 1 : 0, x); }     /* the direction of an infinite number: its infinite parts count 1, the others 0 */
static double or_zero(double x) { return isnan(x) ? copysign(0, x) : x; }
static double complex times(double a, double b, double c, double d) { return CMPLX(a * c - b * d, a * d + b * c); }

double complex __muldc3(double a, double b, double c, double d) {
  double complex z = times(a, b, c, d);
  if (!isnan(creal(z)) || !isnan(cimag(z))) return z;
  int left = isinf(a) || isinf(b), right = isinf(c) || isinf(d);           /* no number came out: is the product infinite? */
  if (!left && !right && !isinf(a * c) && !isinf(b * d) && !isinf(a * d) && !isinf(b * c)) return z;
  if (left) { a = unit(a); b = unit(b); }
  if (right) { c = unit(c); d = unit(d); }
  z = times(or_zero(a), or_zero(b), or_zero(c), or_zero(d));
  return CMPLX(INFINITY * creal(z), INFINITY * cimag(z));
}

double complex __divdc3(double a, double b, double c, double d) {
  double u = fabs(c), v = fabs(d), big = u > v ? u : v, C = c, D = d, r, n, x, y; int e = 0;
  if (big > 0 && isfinite(big) && (big < 0x1p-300 || big > 0x1p300)) { frexp(big, &e); C = ldexp(c, -e); D = ldexp(d, -e); }
  if (u < v) { r = C / D; n = fma(C, r, D);                                /* divisor D (1 + r r) up to the factor i */
    if (fabs(r) > 0x1p-1022) { x = fma(a, r, b); y = fma(b, r, -a); } else { x = fma(a / D, C, b); y = fma(b / D, C, -a); } }
  else { r = D / C; n = fma(D, r, C);
    if (fabs(r) > 0x1p-1022) { x = fma(b, r, a); y = fma(-a, r, b); } else { x = fma(b / C, D, a); y = fma(-(a / C), D, b); } }   /* a ratio too small to be exact: the other order */
  x /= n; y /= n;
  if (e) { x = ldexp(x, -e); y = ldexp(y, -e); }
  if (!isnan(x) || !isnan(y)) return CMPLX(x, y);
  if (c == 0 && d == 0 && (!isnan(a) || !isnan(b))) return CMPLX(copysign(INFINITY, c) * a, copysign(INFINITY, c) * b);
  if ((isinf(a) || isinf(b)) && isfinite(c) && isfinite(d)) { a = unit(a); b = unit(b); return CMPLX(INFINITY * (a * c + b * d), INFINITY * (b * c - a * d)); }
  if ((isinf(c) || isinf(d)) && isfinite(a) && isfinite(b)) { c = unit(c); d = unit(d); return CMPLX(0 * (a * c + b * d), 0 * (b * c - a * d)); }
  return CMPLX(x, y);
}
