/* fast_models.c : for speed only.  The operations of models.py with the same whole numbers.  A value holds its ten coefficients (1, x, y, z, xx, xy, xz, yy, yz, zz; real and imaginary parts,
   the parts of the packed number less their bias), its three sizes and its remainder as 64-bit numbers.  Where something does not fit into 59 bits the answer is -1 and the caller takes the
   Python functions for this one operation.  Answers: 1 a value, 0 the value that failed (P_FAIL), -1 does not fit.
   cc -O2 -shared -fPIC -o fast_models.so fast_models.c */
#include <stdint.h>
typedef int64_t N; typedef uint64_t U; typedef __int128 W;
typedef struct { N r[10], i[10], n0, n1, n2, rem, state; } tm;                         /* state: 0 failed, 1 a value, 2 a value that does not fit here */
#define LIM ((N)1 << 59)
#define ONE ((N)1 << 40)
#define NOT INT64_MIN
#define UP(x) (((x) + (ONE - 1)) >> 40)
static inline U mag(N x) { return x < 0 ? -(U)x : (U)x; }
static inline int far(W x) { return x >= LIM || x <= -LIM; }
static inline N hi(N a, N b) { U x = mag(a), y = mag(b); return (N)(x >= y ? x + (5 * y + 11) / 12 : y + (5 * x + 11) / 12); }                  /* nNormHi */
static inline N lo(N a, N b) { U x = mag(a), y = mag(b); if (x < y) { U t = x; x = y; y = t; } U q = (12 * x + 5 * y) / 13; return (N)(x >= q ? x : q); }  /* nNormLo */
static inline N first(const tm *a) { return hi(a->r[1], a->i[1]) + hi(a->r[2], a->i[2]) + hi(a->r[3], a->i[3]); }
static inline N second(const tm *a) { N s = 0; for (int k = 4; k < 10; k++) s += hi(a->r[k], a->i[k]); return s; }
static inline N tail(const tm *a) { return first(a) + second(a) + a->rem; }                                                                      /* pTailExact */
static inline int tighten(tm *o) { o->n0 = hi(o->r[0], o->i[0]); o->n1 = first(o); o->n2 = second(o); if (o->n0 + o->n1 + o->n2 >= LIM) return -1; o->state = 1; return 1; }
static inline int sizes(tm *o, W n0, W n1, W n2, W rem, int tight) {
  if (far(rem)) return -1;
  o->rem = (N)rem; if (tight) return tighten(o);
  if (n0 + n1 + n2 >= LIM) return -1;
  o->n0 = (N)n0; o->n1 = (N)n1; o->n2 = (N)n2; o->state = 1; return 1;
}
#define RE(j, k) ((W)a->r[j] * b->r[k] - (W)a->i[j] * b->i[k])
#define IM(j, k) ((W)a->r[j] * b->i[k] + (W)a->i[j] * b->r[k])
#define PUT(k, T) { W x = T(0, k) + T(k, 0)
static int mul(const tm *a, const tm *b, tm *o, int tight) {
  if (!a->state || !b->state) return 0;
  if (a->state == 2 || b->state == 2) return -1;
  W n0 = UP((W)a->n0 * b->n0) + 2, n1 = UP((W)a->n0 * b->n1 + (W)a->n1 * b->n0) + 8, n2 = UP((W)a->n0 * b->n2 + (W)a->n1 * b->n1 + (W)a->n2 * b->n0) + 17, s = n0 + n1 + n2;
  if (s >= (W)1 << 66) return 0;
  N pa = a->n0 + a->n1 + a->n2, pb = b->n0 + b->n1 + b->n2; W x[10], y[10]; int bad = 0;
  W rem = UP((W)a->n1 * b->n2 + (W)a->n2 * b->n1 + (W)a->n2 * b->n2 + (W)pa * b->rem + (W)pb * a->rem + (W)a->rem * b->rem) + 20;
  if (s >= (W)1 << 64) tight = 1;
  x[0] = RE(0, 0); y[0] = IM(0, 0); for (int k = 1; k < 10; k++) { x[k] = RE(0, k) + RE(k, 0); y[k] = IM(0, k) + IM(k, 0); }
  x[4] += RE(1, 1); y[4] += IM(1, 1); x[5] += RE(1, 2) + RE(2, 1); y[5] += IM(1, 2) + IM(2, 1); x[6] += RE(1, 3) + RE(3, 1); y[6] += IM(1, 3) + IM(3, 1);
  x[7] += RE(2, 2); y[7] += IM(2, 2); x[8] += RE(2, 3) + RE(3, 2); y[8] += IM(2, 3) + IM(3, 2); x[9] += RE(3, 3); y[9] += IM(3, 3);
  for (int k = 0; k < 10; k++) { x[k] >>= 40; y[k] >>= 40; bad |= far(x[k]) | far(y[k]); o->r[k] = (N)x[k]; o->i[k] = (N)y[k]; }
  return bad ? -1 : sizes(o, n0, n1, n2, rem, tight);
}
static int both(const tm *a, const tm *b, tm *o, int sign, int tight) {
  if (!a->state || !b->state) return 0;
  if (a->state == 2 || b->state == 2) return -1;
  int bad = 0; for (int k = 0; k < 10; k++) { o->r[k] = a->r[k] + sign * b->r[k]; o->i[k] = a->i[k] + sign * b->i[k]; bad |= far(o->r[k]) | far(o->i[k]); }
  return bad ? -1 : sizes(o, (W)a->n0 + b->n0, (W)a->n1 + b->n1, (W)a->n2 + b->n2, (W)a->rem + b->rem, tight);
}
static void constant(tm *o, N r, N i) { *o = (tm){0}; o->r[0] = r; o->i[0] = i; o->n0 = hi(r, i); o->state = 1; }
int t_mul(const tm *a, const tm *b, tm *o) { return mul(a, b, o, 0); }
int t_mult(const tm *a, const tm *b, tm *o) { return mul(a, b, o, 1); }
int t_add(const tm *a, const tm *b, tm *o) { return both(a, b, o, 1, 0); }
int t_addt(const tm *a, const tm *b, tm *o) { return both(a, b, o, 1, 1); }
int t_sub(const tm *a, const tm *b, tm *o) { return both(a, b, o, -1, 0); }
int t_subt(const tm *a, const tm *b, tm *o) { return both(a, b, o, -1, 1); }
int t_tighten(const tm *a, tm *o) { if (!a->state) return 0; if (a->state == 2) return -1; *o = *a; return tighten(o); }
int t_neg(const tm *a, tm *o) { if (!a->state) return 0; if (a->state == 2) return -1; *o = *a; for (int k = 0; k < 10; k++) { o->r[k] = -a->r[k]; o->i[k] = -a->i[k]; } return 1; }
int t_poly(const tm *a, tm *o) { if (a->state == 2) return -1; *o = *a; o->rem = 0; return a->state != 0; }
int t_scale(N n, const tm *a, tm *o) {                                                  /* 0 < n < 2^31 */
  if (!a->state) return 0;
  if (a->state == 2) return -1;
  W n0 = (W)n * a->n0, n1 = (W)n * a->n1, n2 = (W)n * a->n2; if (n0 + n1 + n2 >= (W)1 << 64) return 0;
  int bad = 0; for (int k = 0; k < 10; k++) { W x = (W)n * a->r[k], y = (W)n * a->i[k]; bad |= far(x) | far(y); o->r[k] = (N)x; o->i[k] = (N)y; }
  return bad ? -1 : sizes(o, n0, n1, n2, (W)n * a->rem, 0);
}
int t_const(N r, N i, tm *o) { if (far(r) || far(i) || hi(r, i) >= LIM) return -1; constant(o, r, i); return 1; }
int t_var(N r, N i, N rad, N which, tm *o) {                                            /* pVar1, pVar2, pVar3 */
  if (far(r) || far(i) || far(rad) || hi(r, i) + (N)mag(rad) >= LIM) return -1;
  constant(o, r, i); o->r[which] = rad; o->n1 = (N)mag(rad); return 1;
}
int t_scalec(N r, N i, const tm *a, tm *o) { tm c; if (far(r) || far(i) || hi(r, i) >= LIM) return -1; constant(&c, r, i); return mul(&c, a, o, 0); }
int t_turn(N i, const tm *a, tm *o) {                                                   /* pMulW3, pMulW3Sq */
  tm c; constant(&c, -(ONE >> 1), i); int s = mul(&c, a, o, 0); if (s <= 0) return s;
  W rem = o->rem + UP((W)a->n0 + a->n1 + a->n2 + a->rem) + 1; if (far(rem)) return -1;
  o->rem = (N)rem; return 1;
}
N t_tail(const tm *a) { return a->state == 2 ? NOT : tail(a); }
N t_hi(const tm *a) { return a->state == 2 ? NOT : hi(a->r[0], a->i[0]) + tail(a); }
N t_lo(const tm *a) { if (a->state == 2) return NOT; N v = lo(a->r[0], a->i[0]) - tail(a); return v > 0 ? v : 0; }
N t_relo(const tm *a) { return a->state == 2 ? NOT : a->r[0] - tail(a); }
N t_rehi(const tm *a) { return a->state == 2 ? NOT : a->r[0] + tail(a); }
N t_imlo(const tm *a) { return a->state == 2 ? NOT : a->i[0] - tail(a); }
N t_imhi(const tm *a) { return a->state == 2 ? NOT : a->i[0] + tail(a); }
int t_nz(const tm *a) { return !a->state ? 0 : a->state == 2 ? -1 : tail(a) < lo(a->r[0], a->i[0]); }
static W size(W x) { return x < 0 ? -x : x; }
static W whi(W a, W b) { W x = size(a), y = size(b); return x >= y ? x + (5 * y + 11) / 12 : y + (5 * x + 11) / 12; }
int t_precond(const tm *f, const tm *g, N p, N q, N s, N t) {                           /* pPrecond4D; the weights below 2^40 */
  if (!f->state || !g->state) return 0;
  if (f->state == 2 || g->state == 2) return -1;
  W l[4]; for (int k = 0; k < 4; k++) l[k] = (W)p * f->r[k] + (W)q * f->i[k] + (W)s * g->r[k] + (W)t * g->i[k];
  W m = (W)q * f->r[3] - (W)p * f->i[3] + (W)t * g->r[3] - (W)s * g->i[3], u = (W)(second(f) + f->rem), v = (W)(second(g) + g->rem);
  return size(l[1]) + size(l[2]) + whi(l[3], m) + (size(p) + size(q)) * u + (size(s) + size(t)) * v < size(l[0]);
}
int t_words(void) { return (int)(sizeof(tm) / sizeof(N)); }
