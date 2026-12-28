/* fused.h: the fused multiply-add on every machine */
#include <math.h>
#include <stdint.h>
/* a * b + c with one rounding: the processor's instruction, or, on a processor without it, the exact steps (product and sums with their errors, the last but one rounded to odd),
   because the C library's own version for such processors can round a tie to the wrong side */
#if defined(__FMA__) || defined(__aarch64__) || defined(__FP_FAST_FMA)
#define mad __builtin_fma
#else
static inline double sum2(double a, double b, double *e) { const double s = a + b, t = s - a; *e = (a - (s - t)) + (b - t); return s; }
static inline double mad(double a, double b, double c)
{
    const double p = a * b, ca = 134217729. * a, cb = 134217729. * b, ah = ca - (ca - a), bh = cb - (cb - b), al = a - ah, bl = b - bh;
    if (p == 0 || c == 0 || !(fabs(p) > 0x1p-900) || !(fabs(p) < 0x1p900) || !(fabs(c) > 0x1p-900) || !(fabs(c) < 0x1p900) || !(fabs(a) < 0x1p900) || !(fabs(b) < 0x1p900)) return fma(a, b, c);
    double q = ((ah * bh - p) + ah * bl + al * bh) + al * bl, u, v, w, r;
    const double th = sum2(c, q, &u), vh = sum2(p, th, &v);
    w = sum2(u, v, &r);
    if (r != 0) { union { double d; int64_t i; } k = {w}; if (!(k.i & 1)) k.i += (r > 0) == (w > 0) ? 1 : -1; w = k.d; }
    return vh + w;
}
#endif
