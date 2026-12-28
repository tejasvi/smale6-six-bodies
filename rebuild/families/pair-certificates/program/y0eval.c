/* The quotient or the power of a complex number is formed in the order of steps of CPython (Objects/complexobject.c), written again here for single numbers:
   Copyright (c) 2001-2025 Python Software Foundation, PSF-2.0; the licence text stands in THIRD_PARTY of this release. */
/* y0eval.c : the values of the pair equations at many points in doubles, step by step as Python does it with its complex and real numbers (no fused steps: compile with -ffp-contract=off)
   prog: rows op, a, b, c (op 0 v, 1 c, 2 a, 3 s, 4 m, 5 n, 6 k, 7 p, 8 d); a step is real only where all it uses are the real parameters */
#include <stdint.h>
#include <math.h>
typedef struct { double r, i; int real; } Z;
static Z prod(Z a, Z b) { Z z; if (a.real && b.real) { z.r = a.r * b.r; z.i = 0; z.real = 1; return z; } if (a.real) { z.r = a.r * b.r; z.i = a.r * b.i; z.real = 0; return z; } if (b.real) { z.r = a.r * b.r; z.i = a.i * b.r; z.real = 0; return z; } double ac = a.r * b.r, bd = a.i * b.i, ad = a.r * b.i, bc = a.i * b.r; z.r = ac - bd; z.i = ad + bc; z.real = 0; return z; }
int y0eval(const int64_t *prog, int n, const int *outs, int nout, const double *pc, int np, const double *u, int nu, int points, double *f) {
  Z R[2048]; if (n > 2048) return 1;
  for (int q = 0; q < points; q++, u += 2 * nu) { const int64_t *p = prog;
    for (int t = 0; t < n; t++, p += 4) { Z z = {0, 0, 0}; const Z *x = R + p[1], *y = R + p[2];
      switch (p[0]) {
        case 0: if (p[1] < np) { z.r = pc[p[1]]; z.real = 1; } else if (p[1] < np + nu) { z.r = u[2 * (p[1] - np)]; z.i = u[2 * (p[1] - np) + 1]; } else z.real = 1; break;
        case 1: z.r = (double)p[1]; z.i = (double)p[2]; break;
        case 2: z.r = x->r + y->r; z.i = x->real ? y->i : y->real ? x->i : x->i + y->i; z.real = x->real && y->real; break;
        case 3: z.r = x->r - y->r; z.i = x->real ? (y->real ? 0 : -y->i) : y->real ? x->i : x->i - y->i; z.real = x->real && y->real; break;
        case 4: z = prod(*x, *y); break;
        case 5: z.r = -x->r; z.i = -x->i; z.real = x->real; break;
        case 6: { Z k = {(double)p[2], (double)p[3], 0}; z = prod(k, *x); break; }
        case 7: if (x->real) { z.r = pow(x->r, (double)p[2]); z.real = 1; } else { Z r = {1, 0, 0}, s = *x; for (long m = 1, e = (long)p[2]; e >= m; m <<= 1) { if (e & m) r = prod(r, s); s = prod(s, s); } z = r; } break;
        default: z.r = ldexp((double)p[1], (int)-p[3]); z.i = ldexp((double)p[2], (int)-p[3]); }
      R[t] = z; }
    for (int k = 0; k < nout; k++) { *f++ = R[outs[k]].r; *f++ = R[outs[k]].real ? 0 : R[outs[k]].i; } }
  return 0;
}
