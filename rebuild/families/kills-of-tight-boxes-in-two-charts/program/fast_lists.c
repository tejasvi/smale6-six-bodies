/* fast_lists.c : for speed only.  The values of one leaf that midlist.py computes with taylor.py and leaf.py, the same whole numbers (units of 2^-80), packed into one whole number and written in hexadecimal.
   A Taylor model has a value, three linear and six quadratic coefficients and an error.  All numbers have 512 bits; if one comes near that size, the answer is -1 and the caller takes the slow way.
   cc -O2 -std=gnu2x -shared -fPIC -o fast_lists.so fast_lists.c          (gcc 14 or later) */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef signed _BitInt(512) Z; typedef unsigned _BitInt(512) U;
typedef struct { Z c, l[3], q[6], e; } T; typedef struct { T r, i; } C;
static const int PS[6] = {0, 0, 0, 1, 1, 2}, PT[6] = {0, 1, 2, 1, 2, 2}; enum { K = 3, SLOTS = 1024 };
static const Z SC = (Z)1 << 80; static Z h[3], sums; static int far;
static Z mag(Z x) { return x < 0 ? -x : x; }
static Z down(Z a) { return a >= 0 ? a >> 80 : -((-a + SC - 1) >> 80); }                    /* a / 2^80, cut downwards */
static Z up(Z a) { return a >= 0 ? (a + SC - 1) >> 80 : -((-a) >> 80); }                     /* a / 2^80, cut upwards */
static Z up2(Z a) { return (a + ((Z)1 << 160) - 1) >> 160; }                                 /* a / 2^160 upwards, a not negative */
static Z floordiv(Z a, Z b) { Z q = a / b; return a % b != 0 && a < 0 ? q - 1 : q; }         /* b positive */
static Z ceildiv(Z a, Z b) { return -floordiv(-a, b); }
static void look(const T *a) { static const Z L = (Z)1 << 150; if (mag(a->c) > L || mag(a->e) > L) far = 1; for (int t = 0; t < 3; t++) if (mag(a->l[t]) > L) far = 1; for (int p = 0; p < 6; p++) if (mag(a->q[p]) > L) far = 1; }
static T number(Z x) { T a; memset(&a, 0, sizeof a); a.c = x; return a; }
static C constant(Z re, Z im) { C z = {number(re), number(im)}; return z; }
static Z linear(const T *a) { Z s = 0; for (int t = 0; t < 3; t++) s += mag(a->l[t]) * h[t]; return up(s); }
static Z quadratic(const T *a) { Z s = 0; for (int p = 0; p < 6; p++) if (a->q[p] != 0) s += mag(a->q[p]) * h[PS[p]] * h[PT[p]]; return up2(s); }
static Z spread(const T *a) { return linear(a) + quadratic(a) + a->e; }
static Z size(const T *a) { return mag(a->c) + spread(a); }
static T add(const T *a, const T *b) { T o; o.c = a->c + b->c; for (int t = 0; t < 3; t++) o.l[t] = a->l[t] + b->l[t]; for (int p = 0; p < 6; p++) o.q[p] = a->q[p] + b->q[p]; o.e = a->e + b->e; return o; }
static T neg(const T *a) { T o; o.c = -a->c; for (int t = 0; t < 3; t++) o.l[t] = -a->l[t]; for (int p = 0; p < 6; p++) o.q[p] = -a->q[p]; o.e = a->e; return o; }
static T sub(const T *a, const T *b) { T n = neg(b); return add(a, &n); }
typedef struct { Z l, q; } M;                                                                /* sizes of the linear and the quadratic part */
static M sizes(const T *a) { M m = {linear(a), quadratic(a)}; return m; }
static T mul(const T *a, const T *b, M x, M y) {
  T o; o.c = down(a->c * b->c); for (int t = 0; t < 3; t++) o.l[t] = down(a->c * b->l[t] + b->c * a->l[t]);
  for (int p = 0; p < 6; p++) { int s = PS[p], t = PT[p]; Z m = a->l[s] * b->l[t]; if (s != t) m += a->l[t] * b->l[s]; o.q[p] = down(a->c * b->q[p] + b->c * a->q[p] + m); }
  o.e = up(mag(a->c) * b->e + mag(b->c) * a->e + (x.l + x.q + a->e) * (y.l + y.q + b->e) - x.l * y.l) + 1 + sums; return o;
}
static C cadd(const C *z, const C *w) { C o = {add(&z->r, &w->r), add(&z->i, &w->i)}; return o; }
static C csub(const C *z, const C *w) { C o = {sub(&z->r, &w->r), sub(&z->i, &w->i)}; return o; }
static C cmul(const C *z, const C *w) {
  look(&z->r); look(&z->i); look(&w->r); look(&w->i); M a = sizes(&z->r), b = sizes(&z->i), c = sizes(&w->r), d = sizes(&w->i);
  T p = mul(&z->r, &w->r, a, c), q = mul(&z->i, &w->i, b, d), r = mul(&z->r, &w->i, a, d), s = mul(&z->i, &w->r, b, c); C o = {sub(&p, &q), add(&r, &s)}; return o;
}
static void inverse(const C *z, Z *x, Z *y) { Z a = z->r.c, b = z->i.c, d = a * a + b * b; if (d == 0) { *x = *y = 0; return; } *x = floordiv((a << 160), d); *y = floordiv(-(b << 160), d); }
static C defect(const C *z, Z x, Z y) { C R = constant(x, y), p = cmul(z, &R), one = constant(SC, 0); return csub(&one, &p); }
static int reciprocal(const C *z, C *out) {
  Z x, y; inverse(z, &x, &y); C d = defect(z, x, y); Z rho = size(&d.r) + size(&d.i); if (!(rho < SC)) return 0;
  C one = constant(SC, 0), R = constant(x, y), s = cadd(&one, &d); *out = cmul(&R, &s); Z e = ceildiv((mag(x) + mag(y)) * rho * rho, SC * (SC - rho)) + 1; out->r.e += e; out->i.e += e; return 1;
}
static Z root(Z n) { if (n <= 0) return 0; int b = 0; for (Z m = n; m; m >>= 1) b++; Z x = (Z)1 << ((b + 1) / 2); for (;;) { Z y = (x + n / x) >> 1; if (y >= x) return x; x = y; } }
static int squareroot(const C *z, C *out) {
  Z a = z->r.c, b = z->i.c, n = root(a * a + b * b), x = root((SC * (n + a)) >> 1), y = root((SC * (n - a)) >> 1); if (b < 0) y = -y;
  C two = constant(2 * x, 2 * y); Z u, v; inverse(&two, &u, &v); C d = defect(&two, u, v); Z m = (mag(x) + mag(y)) >> 1; if (!(size(&d.r) + size(&d.i) < SC && m > 0)) return 0;
  C R = constant(x, y), s = cmul(&R, &R), q = csub(z, &s), inv; if (!reciprocal(&two, &inv)) return 0;
  C t = cmul(&q, &inv); *out = cadd(&R, &t); Z D = size(&q.r) + size(&q.i); if (D > ((Z)1 << 170)) far = 1; Z e = ceildiv((D * D) << 160, 2 * m * m * m) + 1; out->r.e += e; out->i.e += e; return spread(&out->r) < out->r.c;
}
/* the steps: code 0 var slot, 1 constant (number of the pair), 2 neg, 3 conj, 4 add, 5 sub, 6 mul, 7 store in slot, 8 reciprocal of slot, 9 square root of slot; before each step the slots that it reads */
typedef struct { int steps, kept, *start, *code, *arg, *reads, *readfrom, *keep; Z *cst; } Program; static Program P[2]; static C env[SLOTS], stack[64]; static char there[SLOTS];
static Z take(const unsigned char *b) { Z x; memcpy(&x, b, 64); return x; }
int program(int which, int steps, int codes, int reads, int kept, int constants, const int32_t *start, const int32_t *code, const int32_t *arg, const int32_t *readfrom, const int32_t *read, const int32_t *keep, const unsigned char *cst) {
  Program *p = &P[which]; p->steps = steps; p->kept = kept;
#define COPY(f, from, n) p->f = malloc(sizeof(int) * (n)); for (int i = 0; i < (n); i++) p->f[i] = from[i]
  COPY(start, start, steps + 1); COPY(code, code, codes); COPY(arg, arg, codes); COPY(readfrom, readfrom, steps + 1); COPY(reads, read, reads); COPY(keep, keep, kept); p->cst = malloc(64 * (size_t)(constants ? constants : 1)); for (int i = 0; i < constants; i++) p->cst[i] = take(cst + 64 * i);
  return (int)sizeof(Z);
}
/* in: slots with their numbers (value, two linear, three quadratic coefficients, error; real part, then imaginary part), then the third centre, the three half widths, the margin; all with 64 bytes, lowest first.  out: the packed number in hexadecimal; the answer is its length */
long leaf(int which, int n, const int32_t *slot, const unsigned char *in, char *out, long room) {
  static const Z HALF = 604462909807314587353088wb, OMEGA = 1046960471077192669696698wb; Program *p = &P[which]; far = 0; memset(there, 0, sizeof there); for (int i = 0; i < 94; i++) { env[i] = constant(0, 0); there[i] = 1; }
  for (int j = 0; j < n; j++) { C z = constant(0, 0); for (int q = 0; q < 2; q++) { T *t = q ? &z.i : &z.r; const unsigned char *b = in + 64 * (14 * j + 7 * q); t->c = take(b); t->l[0] = take(b + 64); t->l[1] = take(b + 128); t->q[0] = take(b + 192); t->q[1] = take(b + 256); t->q[3] = take(b + 320); t->e = take(b + 384); } if (slot[j] < 0 || slot[j] >= SLOTS) return -2; env[slot[j]] = z; there[slot[j]] = 1; }
  const unsigned char *b = in + 64 * 14 * n; Z centre = take(b), margin = take(b + 256); for (int t = 0; t < 3; t++) h[t] = take(b + 64 * (1 + t));
  sums = 0; for (int t = 0; t < 3; t++) sums += up(h[t]) + 1; for (int q = 0; q < 6; q++) sums += ceildiv(h[PS[q]] * h[PT[q]], (Z)1 << 160) + 1;
  env[8] = constant(centre, 0); env[8].r.l[2] = SC; env[9] = constant(-HALF, OMEGA); env[10] = constant(-HALF, -OMEGA); env[9].r.e = env[9].i.e = env[10].r.e = env[10].i.e = 1; there[8] = there[9] = there[10] = 1;
  for (int s = 0; s < p->steps; s++) { int all = 1, last = p->start[s + 1] - 1, to = p->arg[last], d = 0; for (int r = p->readfrom[s]; r < p->readfrom[s + 1]; r++) all &= there[p->reads[r]]; there[to] = 0; if (!all) continue;
    for (int k = p->start[s]; k <= last; k++) { int c = p->code[k], a = p->arg[k]; if (d > 60) return -2;
      if (c == 0) stack[d++] = env[a]; else if (c == 1) stack[d++] = constant(p->cst[2 * a], p->cst[2 * a + 1]); else if (c == 2) { stack[d - 1].r = neg(&stack[d - 1].r); stack[d - 1].i = neg(&stack[d - 1].i); } else if (c == 3) stack[d - 1].i = neg(&stack[d - 1].i);
      else if (c == 4) { stack[d - 2] = cadd(&stack[d - 2], &stack[d - 1]); d--; } else if (c == 5) { stack[d - 2] = csub(&stack[d - 2], &stack[d - 1]); d--; } else if (c == 6) { stack[d - 2] = cmul(&stack[d - 2], &stack[d - 1]); d--; }
      else if (c == 7) { env[a] = stack[--d]; there[a] = 1; } else if (c == 8 || c == 9) { C z; int ok = c == 8 ? reciprocal(&env[a], &z) : squareroot(&env[a], &z); if (!ok) break; stack[d++] = z; } else return -2; }
    if (far) return -1; }
  static U v[SLOTS * 22]; long m = 0; int w = 1; for (int j = 0; j < p->kept; j++) { int a = p->keep[j]; if (!there[a]) continue; for (int q = 0; q < 2; q++) { const T *t = q ? &env[a].i : &env[a].r; Z x[11] = {t->c, t->l[0], t->l[1], t->l[2], t->q[0], t->q[1], t->q[2], t->q[3], t->q[4], t->q[5], t->e + margin}; look(t); for (int i = 0; i < 11; i++) v[m++] = x[i] >= 0 ? (U)(2 * x[i]) : (U)(-2 * x[i] - 1); } }
  if (far) return -1;
  for (long i = 0; i < m; i++) { int b2 = w; while (v[i] >> b2) b2++; w = b2; }
  long bits = m * w, words = bits / 64 + 10; uint64_t *B = calloc(words, 8); for (long i = 0; i < m; i++) { long at = i * w; int sh = at & 63; U x = v[i]; long k = at >> 6; B[k] ^= (uint64_t)x << sh; x = x >> (64 - sh); while (x) { B[++k] ^= (uint64_t)x; x >>= 64; } }
  long top = words - 1; while (top > 0 && !B[top]) top--; if (18 + 16 * (top + 1) > room) { free(B); return -3; } static const char D[] = "0123456789abcdef"; long o = 0; out[o++] = '0'; out[o++] = 'x'; int lead = 1; for (long k = top; k >= 0; k--) for (int s = 60; s >= 0; s -= 4) { int g = (B[k] >> s) & 15; if (lead && !g && (k || s)) continue; lead = 0; out[o++] = D[g]; } free(B); return o;
}
