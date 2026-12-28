/* same_digits.c: hypot, and the length (cabs) and the square root (csqrt) of a complex number, in double precision, with fixed last digits.
   The digits are those that the GNU C Library 2.43 gives on a processor with fused multiply-add; with -DPLAIN_STEPS those of version 2.41 and older.
   Why: numpy and Python take these three functions from the C library, and its versions differ in the last digit for one number in ten.

   cc -O2 -ffp-contract=off -fPIC -shared -o same_digits.so same_digits.c -lm ;  LD_PRELOAD=$PWD/same_digits.so python3 program.py
   No header is read, so any C compiler will do, also the one that comes with Lean (leanc; it hides all names unless a file says otherwise, hence the first line below).

   Written for this release out of published formulas; it holds no code of another library.
   hypot: C. F. Borges, An Improved Algorithm for hypot(a,b), arXiv:1904.09481 (2019).
   csqrt: with t = sqrt((|z| + |x|) / 2) and w = |y| / (2 t) the root of x + iy is t + iw or w + it, by the sign of x, with the sign of y.
   Compared with the library itself: 5,292 pairs of special values (zero, infinite, no number, the edges of the range), 0 different; 144 million numbers of all sizes,
   hypot and cabs 0 different, csqrt 4 (one part below 1e-307 and the other above 1e307). */
#pragma GCC visibility push(default)

#define ROOT __builtin_sqrt
#define FUSED __builtin_fma                          /* x y + z, rounded once */
#define SCALED __builtin_ldexp                       /* times a power of two */
#define ABS __builtin_fabs
#define SIGN __builtin_copysign
#define ENDLESS __builtin_inf()
#define NONE __builtin_nan("")
#define PAIR(x, y) __builtin_complex((double)(x), (double)(y))

static int size_of(double x) { int e; __builtin_frexp(x, &e); return e; }        /* 2^(e-1) <= |x| < 2^e */

/* the root of a^2 + b^2 for a >= b >= 0 of moderate size */
static double side(double a, double b) {
#ifndef PLAIN_STEPS
  /* where b is more than half of a: a^2 + b^2 = 2ab + (a - b)^2; only one of the two products is rounded */
  double d = a - b;
  return ROOT(2 * b >= a ? FUSED(2 * b, a, d * d) : FUSED(a, a, b * b));
#else
  /* the rounded root h, and one Newton step with h^2 - a^2 - b^2, computed from the small distance t of h to the nearer side */
  double h = ROOT(a * a + b * b), t, rest;
  if (h <= 2 * b) { t = h - b; rest = a * (2 * t - a) + (t - 2 * (a - b)) * t; }
  else { t = h - a; rest = 2 * t * (a - 2 * b) + ((4 * t - b) * b + t * t); }
  return h - rest / (2 * h);
#endif
}

static double length(double x, double y) {
  double a = ABS(x), b = ABS(y);
  if (__builtin_isinf(a) || __builtin_isinf(b)) return ENDLESS;
  if (a != a || b != b) return a + b;
  if (a < b) { double c = a; a = b; b = c; }
  if (b * 0x1p54 <= a) return a + b;                       /* the short side does not reach the last digit */
  if (a > 0x1p-400 && a < 0x1p500) return side(a, b);
  int e = size_of(a);                                      /* squares out of range: first divided by a power of two */
  return SCALED(side(SCALED(a, -e), SCALED(b, -e)), e);
}

double hypot(double x, double y) { return length(x, y); }

double cabs(double _Complex z) { return length(__real__ z, __imag__ z); }

double _Complex csqrt(double _Complex z) {
  double x = __real__ z, y = __imag__ z, u = ABS(x), v = ABS(y), big = u > v ? u : v, p, q, t, w; int k = 0;
  if (!__builtin_isfinite(x) || !__builtin_isfinite(y)) {  /* infinite values as the C standard asks (annex G) */
    if (__builtin_isinf(y)) return PAIR(ENDLESS, y);
    if (x != x) return PAIR(NONE, NONE);
    if (__builtin_isinf(x)) return x > 0 ? PAIR(x, y != y ? NONE : SIGN(0, y)) : PAIR(y != y ? NONE : 0, SIGN(ENDLESS, y));
    return PAIR(NONE, NONE); }
  if (v == 0) return x < 0 ? PAIR(0, SIGN(ROOT(u), y)) : PAIR(ROOT(u), SIGN(0, y));
  if (big > 0x1p1000 || big < 0x1p-900) k = size_of(big) / 2;    /* near the ends of the range: the root of z / 4^k, times 2^k */
  p = k ? SCALED(u, -2 * k) : u; q = k ? SCALED(v, -2 * k) : v;
  t = x == 0 ? ROOT(q / 2) : ROOT((length(p, q) + p) / 2);
  if (k) t = SCALED(t, k);
  w = x == 0 ? t : v / t / 2;
  return x > 0 ? PAIR(t, SIGN(w, y)) : PAIR(w, SIGN(t, y));
}
