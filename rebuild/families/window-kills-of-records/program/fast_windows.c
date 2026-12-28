/* fast_windows.c : for speed only.  The operations of the class AffOps (symtm_exact_v1.py) with the same whole numbers: polynomials of degree 3 in three variables, 20 coefficients with 1024 bits each,
   an error and a bound for the sum of the absolute values; the packed numbers of mixtm4_twin_v1.py hold the same coefficients.  Every guard and every way in which a value can fail is the one of the Python functions.
   If an error becomes larger than 2^1000, the function answers -1 and the caller takes the Python functions for this operation.
   cc -O2 -std=gnu2x -shared -fPIC -o fast_windows.so fast_windows.c          (gcc 14 or later) */
#include <stdint.h>
#include <string.h>
typedef signed _BitInt(1024) Z; typedef unsigned _BitInt(1024) U; typedef signed _BitInt(4096) V;
enum { D = 3, M = 20, SYM = 6, SLOTS = 76, BYTES = 128 };
typedef struct { Z d[M], e, b; } pm; typedef struct { pm r, i; } ct; typedef struct { int32_t n, has[SYM]; ct c, a[SYM]; Z r; } aff;
static const int COUNT[5] = {1, 4, 10, 20, 20}, DEG[M] = {0, 1,1,1, 2,2,2,2,2,2, 3,3,3,3,3,3,3,3,3,3}; static int place[M][M], slot[M], ready, S; static int far;
#define LIMIT ((V)1 << 1023)
static void prepare(void) {
  int t[M][3], n = 0;
  for (int d = 0; d <= D; d++) for (int i = 0; i <= d; i++) for (int j = 0; j <= i; j++) { t[n][0] = d - i; t[n][1] = i - j; t[n][2] = j; slot[n] = t[n][0] + 19 * t[n][1] + 25 * t[n][2]; n++; }
  for (int x = 0; x < M; x++) for (int y = 0; y < M; y++) { place[x][y] = -1; for (int z = 0; z < M; z++) if (t[z][0] == t[x][0] + t[y][0] && t[z][1] == t[x][1] + t[y][1] && t[z][2] == t[x][2] + t[y][2]) place[x][y] = z; } ready = 1;
}
static Z mag(Z x) { return x < 0 ? -x : x; }
static Z put(V x) { if (x >= ((V)1 << 1000)) { far = 1; return 0; } return (Z)x; }                                       /* an error; never negative */
static V up(V x, int k) { return (x + ((V)1 << k) - 1) >> k; }
static V ceildiv(V n, V d) { return d == 0 ? 0 : (n + d - 1) / d; }
static V less(V a, V b) { return a >= b ? a - b : 0; }
static int bits(V x) { int b = 0; while (x >> b) b += 64; while (b && !((x >> (b - 1)) & 1)) b--; return b; }
static Z sum(const pm *x) { Z s = 0; for (int k = 0; k < M; k++) s += mag(x->d[k]); return s; }
static V size(const pm *x) { return (V)sum(x) + x->e; }
static V csize(const ct *x) { return size(&x->r) + size(&x->i); }
static void fail(pm *o, V e) { memset(o->d, 0, sizeof o->d); o->e = put(e); o->b = 0; }
static void constant(pm *o, V v) { V m = v < 0 ? -v : v; memset(o, 0, sizeof *o); if (m < LIMIT) { o->d[0] = (Z)v; o->b = (Z)m; } else o->e = put(m); }
static void cconstant(ct *o, V re, V im) { constant(&o->r, re); constant(&o->i, im); }
static void add(pm *o, const pm *x, const pm *y) { V s = (V)x->b + y->b; if (s < LIMIT) { for (int k = 0; k < M; k++) o->d[k] = x->d[k] + y->d[k]; o->e = put((V)x->e + y->e); o->b = (Z)s; } else fail(o, size(x) + size(y)); }
static void neg(pm *o, const pm *x) { for (int k = 0; k < M; k++) o->d[k] = -x->d[k]; o->e = x->e; o->b = x->b; }
static void sub(pm *o, const pm *x, const pm *y) { V s = (V)x->b + y->b; if (s < LIMIT) { for (int k = 0; k < M; k++) o->d[k] = x->d[k] - y->d[k]; o->e = put((V)x->e + y->e); o->b = (Z)s; } else fail(o, size(x) + size(y)); }
static void scale(pm *o, Z v, const pm *x) { V m = (V)mag(v), s = (V)x->b * m; if (s < LIMIT) { for (int k = 0; k < M; k++) o->d[k] = x->d[k] * v; o->e = put((V)x->e * m); o->b = (Z)s; } else fail(o, size(x) * m); }
static void cadd(ct *o, const ct *x, const ct *y) { add(&o->r, &x->r, &y->r); add(&o->i, &x->i, &y->i); }
static void csub(ct *o, const ct *x, const ct *y) { sub(&o->r, &x->r, &y->r); sub(&o->i, &x->i, &y->i); }
static void cneg(ct *o, const ct *x) { neg(&o->r, &x->r); neg(&o->i, &x->i); }
static void cscale(ct *o, const ct *x, Z kr, Z ki) {
  ct t; pm a, b; if (ki == 0) { scale(&t.r, kr, &x->r); scale(&t.i, kr, &x->i); } else if (kr == 0) { scale(&a, ki, &x->i); neg(&t.r, &a); scale(&t.i, ki, &x->r); }
  else { scale(&a, kr, &x->r); scale(&b, ki, &x->i); sub(&t.r, &a, &b); scale(&a, kr, &x->i); scale(&b, ki, &x->r); add(&t.i, &a, &b); } *o = t;
}
static void product(Z *o, const Z *x, const Z *y) {                /* terms up to degree 3, each cut downwards by S bits */
  Z s[M]; memset(s, 0, sizeof s); for (int a = 0; a < M; a++) if (x[a] != 0) for (int b = 0; b < COUNT[D - DEG[a]]; b++) if (y[b] != 0) s[place[a][b]] += x[a] * y[b]; for (int k = 0; k < M; k++) o[k] = s[k] >> S;
}
static V tails(const pm *x, const pm *y) {                         /* what the terms above degree 3 can be together */
  V n[D + 1] = {0}, m[D + 2] = {0}, s = 0; for (int k = 0; k < M; k++) { n[DEG[k]] += (V)mag(x->d[k]); m[DEG[k]] += (V)mag(y->d[k]); } for (int d = D - 1; d >= 0; d--) m[d] += m[d + 1]; for (int i = 0; i < D; i++) s += n[i + 1] * m[D - i]; return s;
}
static void times(ct *o, const ct *x, const ct *y, int errors) {
  const pm *a = &x->r, *b = &x->i, *c = &y->r, *d = &y->i; ct t; V g = 2 * (((V)a->b + b->b) * ((V)c->b + d->b));
  if (g < LIMIT) { Z p[M], q[M], r[M], u[M]; for (int k = 0; k < M; k++) u[k] = a->d[k] + b->d[k]; product(p, c->d, u); for (int k = 0; k < M; k++) u[k] = c->d[k] + d->d[k]; product(q, b->d, u); for (int k = 0; k < M; k++) u[k] = d->d[k] - c->d[k]; product(r, a->d, u);
    for (int k = 0; k < M; k++) { t.r.d[k] = p[k] - q[k]; t.i.d[k] = p[k] + r[k]; } t.r.b = sum(&t.r); t.i.b = sum(&t.i); t.r.e = t.i.e = 0;
    if (errors) { V na = sum(a), nb = sum(b), nc = sum(c), nd = sum(d), ea = a->e, eb = b->e, ec = c->e, ed = d->e;
      t.r.e = put(up(na * ec + nc * ea + nb * ed + nd * eb + ea * ec + eb * ed + tails(a, c) + tails(b, d), S) + 2 * M); t.i.e = put(up(na * ed + nd * ea + nb * ec + nc * eb + ea * ed + eb * ec + tails(a, d) + tails(b, c), S) + 2 * M); } }
  else if (errors) { V E = up((size(a) + size(b)) * (size(c) + size(d)), S); fail(&t.r, E); fail(&t.i, E); } else { fail(&t.r, 0); fail(&t.i, 0); }
  *o = t;
}
static void wider(ct *o, V e) { o->r.e = put((V)o->r.e + e); o->i.e = put((V)o->i.e + e); }
/* reciprocal and square root (m9mixr_twin_v1.py) */
static void seed(ct *o, const ct *z) { V a = z->r.d[0], b = z->i.d[0], ma = a < 0 ? -a : a, mb = b < 0 ? -b : b, d = ma * ma + mb * mb; if (d == 0) { memset(o, 0, sizeof *o); return; } V p = (ma << (2 * S)) / d, q = (mb << (2 * S)) / d; cconstant(o, a < 0 ? -p : p, b < 0 ? q : -q); }
static int centrebits(const ct *z) { Z a = mag(z->r.d[0]), b = mag(z->i.d[0]); return bits((V)(a <= b ? b : a)); }
static void iterate(ct *y, const ct *z) { ct t, two; for (int i = 0; i < 3; i++) { times(&t, z, y, 0); cconstant(&two, (V)2 << S, 0); csub(&t, &two, &t); times(y, y, &t, 0); } }
static void inverse(ct *y, const ct *z) { int k = S - 1 - centrebits(z); if (k <= 0) { seed(y, z); iterate(y, z); return; } ct p; cscale(&p, z, (Z)1 << k, 0); seed(y, &p); iterate(y, &p); cscale(y, y, (Z)1 << k, 0); }
static V defect(const ct *z, const ct *y) { ct t, one; times(&t, z, y, 1); cconstant(&one, (V)1 << S, 0); csub(&t, &one, &t); return csize(&t); }
static int reciprocal(ct *y, const ct *z) { inverse(y, z); V dl = defect(z, y); int ok = dl < ((V)1 << S); wider(y, ceildiv(csize(y) * dl, less((V)1 << S, dl))); return ok; }
static V root(V n) { if (n <= 0) return 0; V x = (V)1 << ((bits(n) + 1) >> 1); for (int i = 0; i < 128; i++) { V y = (x + n / x) >> 1; if (x <= y) return x; x = y; } return x; }
static void rootseed(ct *o, const ct *z) { V a = z->r.d[0], b = z->i.d[0], A = (a < 0 ? -a : a) << S, B = (b < 0 ? -b : b) << S, N = root(A * A + B * B), p = a < 0 ? less(N, A) : N + A, q = a < 0 ? N + A : less(N, A); V re = root(p >> 1), im = root(q >> 1); cconstant(o, re, b < 0 ? -im : im); }
static void root0(ct *o, const ct *z) {
  ct s, r, zh, half, three, t; rootseed(&s, z); seed(&r, &s); cconstant(&half, (V)1 << (S - 1), 0); times(&zh, z, &half, 0); cconstant(&three, (V)3 << (S - 1), 0);
  for (int i = 0; i < 3; i++) { times(&t, &r, &r, 0); times(&t, &zh, &t, 0); csub(&t, &three, &t); times(&r, &r, &t, 0); } times(o, z, &r, 0);
}
static void rooty(ct *y, const ct *z) { int k = S - 2 - centrebits(z); k = k < 0 ? 0 : k >> 1; if (k == 0) { root0(y, z); return; } ct p, t, f; cscale(&p, z, (Z)1 << (2 * k), 0); root0(&t, &p); cconstant(&f, (V)1 << (S - k), 0); times(y, &t, &f, 0); }
static int positive(const pm *x) { return size(x) < 2 * (V)x->d[0]; }
static void squareroot(ct *y, const ct *z) { rooty(y, z); ct t; times(&t, y, y, 1); csub(&t, z, &t); V m = 2 * (V)y->r.d[0] - size(&y->r); wider(y, ceildiv(csize(&t) << S, m < 0 ? 0 : m)); }
/* affine forms */
static V radii(const aff *x, const Z *R) { V s = 0; for (int j = 0; j < x->n; j++) if (x->has[j]) s += csize(&x->a[j]) * (V)R[j]; return s; }
static V spread(const aff *x, const Z *R) { return 2 * radii(x, R) + x->r; }
static void collapsed(ct *o, const aff *x, const Z *R) { *o = x->c; wider(o, ceildiv(radii(x, R) + x->r, (V)1 << S)); }
static void plain(aff *o) { o->n = 0; memset(o->has, 0, sizeof o->has); o->r = 0; }
static void begin(int s) { if (!ready) prepare(); S = s; far = 0; }
int sizes(int which) { return which ? (int)sizeof(ct) : (int)sizeof(aff); }
int a_add(int s, const Z *R, const aff *x, const aff *y, aff *o) { (void)R; begin(s); o->n = x->n > y->n ? x->n : y->n; cadd(&o->c, &x->c, &y->c); for (int j = 0; j < o->n; j++) { int a = j < x->n && x->has[j], b = j < y->n && y->has[j]; o->has[j] = a || b; if (a && b) cadd(&o->a[j], &x->a[j], &y->a[j]); else if (a) o->a[j] = x->a[j]; else if (b) o->a[j] = y->a[j]; } o->r = put((V)x->r + y->r); return -far; }
int a_sub(int s, const Z *R, const aff *x, const aff *y, aff *o) { (void)R; begin(s); o->n = x->n > y->n ? x->n : y->n; csub(&o->c, &x->c, &y->c); for (int j = 0; j < o->n; j++) { int a = j < x->n && x->has[j], b = j < y->n && y->has[j]; o->has[j] = a || b; if (a && b) csub(&o->a[j], &x->a[j], &y->a[j]); else if (a) o->a[j] = x->a[j]; else if (b) cneg(&o->a[j], &y->a[j]); } o->r = put((V)x->r + y->r); return -far; }
int a_neg(int s, const aff *x, aff *o) { begin(s); o->n = x->n; cneg(&o->c, &x->c); for (int j = 0; j < x->n; j++) if ((o->has[j] = x->has[j])) cneg(&o->a[j], &x->a[j]); o->r = x->r; return -far; }
int a_kmul(int s, const aff *x, const Z *k, aff *o) { begin(s); o->n = x->n; cscale(&o->c, &x->c, k[0], k[1]); for (int j = 0; j < x->n; j++) if ((o->has[j] = x->has[j])) cscale(&o->a[j], &x->a[j], k[0], k[1]); o->r = put((V)x->r * ((V)mag(k[0]) + mag(k[1]))); return -far; }
int a_mul(int s, const Z *R, const aff *x, const aff *y, aff *o) {
  begin(s); ct p, q; o->n = x->n > y->n ? x->n : y->n;
  for (int j = 0; j < o->n; j++) { int a = j < x->n && x->has[j], b = j < y->n && y->has[j]; o->has[j] = a || b; if (b) times(&p, &x->c, &y->a[j], 1); if (a) times(&q, &x->a[j], &y->c, 1); if (a && b) cadd(&o->a[j], &p, &q); else if (a) o->a[j] = q; else if (b) o->a[j] = p; }
  V sx = spread(x, R), sy = spread(y, R), t = ((csize(&x->c) * (V)y->r + csize(&y->c) * (V)x->r) << S); if (bits(sx) + bits(sy) > 4000) far = 1; o->r = put(up(sx * sy + t, 2 * S)); times(&o->c, &x->c, &y->c, 1); return -far;
}
int a_inv(int s, const Z *R, const aff *x, aff *o) {
  begin(s); ct y, y2, t; reciprocal(&y, &x->c); times(&y2, &y, &y, 1); o->n = x->n; for (int j = 0; j < x->n; j++) if ((o->has[j] = x->has[j])) { times(&t, &x->a[j], &y2, 1); cneg(&o->a[j], &t); }
  V sb = spread(x, R), my = csize(&y), my2 = csize(&y2); if (2 * bits(sb) + bits(my) + bits(my2) > 4000 || S + 3 * S > 4000) { far = 1; return -1; } o->r = put(up((V)x->r * my2, S) + ceildiv(sb * sb * my2 * my, less((V)1 << (3 * S), sb * my) << S)); o->c = y; return -far;
}
int a_invok(int s, const Z *R, const aff *x) { begin(s); ct y; int ok = reciprocal(&y, &x->c); V sb = spread(x, R), my = csize(&y); if (far) return -1; return ok && sb * my < ((V)1 << (3 * S)); }
int a_cnj(int s, const Z *R, const aff *x, aff *o) { begin(s); ct t; collapsed(&t, x, R); plain(o); o->c.r = t.r; neg(&o->c.i, &t.i); return -far; }
int a_sqrt(int s, const Z *R, const aff *x, aff *o) { begin(s); ct t; collapsed(&t, x, R); plain(o); squareroot(&o->c, &t); return -far; }
int a_sqrtok(int s, const Z *R, const aff *x) { begin(s); ct t, y; collapsed(&t, x, R); rooty(&y, &t); int ok = positive(&y.r); return far ? -1 : ok; }
int a_collapse(int s, const Z *R, const aff *x, ct *o) { begin(s); collapsed(o, x, R); return -far; }
int c_mul(int s, const ct *x, const ct *y, ct *o, int errors) { begin(s); times(o, x, y, errors); return -far; }
int c_sqrt(int s, const ct *x, ct *o) { begin(s); squareroot(o, x); return -far; }
int c_sqrtok(int s, const ct *x) { begin(s); ct y; rooty(&y, x); int ok = positive(&y.r); return far ? -1 : ok; }
/* from and to the packed whole number of Python: 77 parts of 1024 bits, lowest first, two's complement */
int in_pm(const unsigned char *v, const unsigned char *e, const unsigned char *b, pm *o) {
  begin(0); U R; unsigned carry = 0; int k = 0, next[SLOTS + 1]; for (int p = 0; p <= SLOTS; p++) next[p] = -1; for (k = 0; k < M; k++) next[slot[k]] = k;
  for (int p = 0; p <= SLOTS; p++) { memcpy(&R, v + p * BYTES, BYTES); U u = R + carry; int over = carry && u == 0; Z z = (Z)u; if (over) carry = 1; else carry = z < 0; if (next[p] >= 0) o->d[next[p]] = z; else if (z != 0) return -1; }
  memcpy(&o->e, e, BYTES); memcpy(&o->b, b, BYTES); return 0;
}
void out_pm(const pm *x, unsigned char *v, unsigned char *e, unsigned char *b) {
  begin(0); Z s[SLOTS + 1]; memset(s, 0, sizeof s); for (int k = 0; k < M; k++) s[slot[k]] = x->d[k]; int borrow = 0; for (int p = 0; p <= SLOTS; p++) { Z z = s[p] - borrow; borrow = z < 0; memcpy(v + p * BYTES, &z, BYTES); } memcpy(e, &x->e, BYTES); memcpy(b, &x->b, BYTES);
}
