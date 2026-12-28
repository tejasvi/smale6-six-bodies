/* fast_forms.c : for speed only.  A list of steps of window_cover.py (its function run_tail) with the same whole numbers: complex polynomials of degree 2 in up to four variables over 2^80 with an error,
   as in gk_tm2_v1.py and tm2mir_v1.py, step by step the same roundings.  A number is a sign with up to 23 words of 64 bits; where one becomes longer the answer is -1 and the caller takes the Python functions.
   cc -O2 -shared -fPIC -o forms.so fast_forms.c          (a 64-bit machine) */
#include <stdint.h>
#include <string.h>
typedef uint64_t L; typedef unsigned __int128 D;
enum { K = 4, Q = 10, N = 23, W = 120, DEPTH = 64 };
typedef struct { int64_t n; L d[N]; } num;                                                   /* sign and number of words, words lowest first; the highest is not 0 */
typedef struct { int64_t n; L d[W]; } big;                                                   /* the same with room for products */
typedef struct { num c, l[K], q[Q], e; } form; typedef struct { form r, i; } pair;           /* centre, slopes, second order terms xx xy xz xw yy yz yw zz zw ww, error */
typedef struct { int k; num h[K]; big hh[Q], sums; } box;                                    /* the half widths, their products, the roundings of one product (hsum + qsum) */
typedef struct { num a, b; big all; } sizes;                                                 /* linmag, quadmag, both and the error */
static const int S[Q] = {0, 0, 0, 0, 1, 1, 1, 2, 2, 3}, T[Q] = {0, 1, 2, 3, 1, 2, 3, 2, 3, 3};
static int far;
static inline int len(int64_t n) { return (int)(n < 0 ? -n : n); }
static int compare(const L *a, int na, const L *b, int nb) { if (na != nb) return na < nb ? -1 : 1; for (int i = na - 1; i >= 0; i--) if (a[i] != b[i]) return a[i] < b[i] ? -1 : 1; return 0; }
static void plus(big *z, int64_t n, const L *d) {                                            /* z += the number (n, d) */
  int nb = len(n), na = len(z->n), minus = z->n < 0, m; L c = 0; if (!nb) return;
  if (!na) { memcpy(z->d, d, sizeof(L) * nb); z->n = n; return; }
  if (minus == (n < 0)) { m = na > nb ? na : nb; if (m + 1 > W) { far = 1; return; }
    for (int i = 0; i < m; i++) { D s = (D)(i < na ? z->d[i] : 0) + (i < nb ? d[i] : 0) + c; z->d[i] = (L)s; c = (L)(s >> 64); }
    if (c) z->d[m++] = c;
    z->n = minus ? -m : m; return; }
  int f = compare(z->d, na, d, nb); if (!f) { z->n = 0; return; }
  const L *x = f > 0 ? z->d : d, *y = f > 0 ? d : z->d; int nx = f > 0 ? na : nb, ny = f > 0 ? nb : na; if (f < 0) minus = !minus;
  for (int i = 0; i < nx; i++) { L u = x[i], v = i < ny ? y[i] : 0, t = u - v, b = u < v; z->d[i] = t - c; c = b | (t < c); }
  while (nx && !z->d[nx - 1]) nx--;
  z->n = minus ? -nx : nx;
}
static void times(big *o, const L *a, int na, const L *b, int nb) {                          /* o = a b, both without sign */
  if (!na || !nb) { o->n = 0; return; }
  if (na + nb > W) { far = 1; o->n = 0; return; }
  memset(o->d, 0, sizeof(L) * (na + nb)); for (int i = 0; i < na; i++) { L c = 0; for (int j = 0; j < nb; j++) { D t = (D)a[i] * b[j] + o->d[i + j] + c; o->d[i + j] = (L)t; c = (L)(t >> 64); } o->d[i + nb] = c; }
  int n = na + nb; if (!o->d[n - 1]) n--;
  o->n = n;
}
static void product(big *o, const big *a, const big *b) { int m = (a->n < 0) != (b->n < 0); big t; times(&t, a->d, len(a->n), b->d, len(b->n)); if (m) t.n = -t.n; o->n = t.n; memcpy(o->d, t.d, sizeof(L) * len(t.n)); }
static void plusproduct(big *z, const num *a, const num *b) { if (!a->n || !b->n) return; big t; times(&t, a->d, len(a->n), b->d, len(b->n)); plus(z, (a->n < 0) != (b->n < 0) ? -t.n : t.n, t.d); }
static void plussize(big *z, const num *a, int64_t n, const L *d) { if (!a->n || !n) return; big t; times(&t, a->d, len(a->n), d, len(n)); plus(z, t.n, t.d); }          /* z += |a| |(n, d)| */
static inline void copy(num *o, const num *a, int sign) { int n = len(a->n); o->n = sign < 0 ? -a->n : a->n; if (o != a) for (int i = 0; i < n; i++) o->d[i] = a->d[i]; }
static void set(big *z, const num *a) { z->n = a->n; memcpy(z->d, a->d, sizeof(L) * len(a->n)); }
static void one(big *z, int bits) { memset(z->d, 0, sizeof(L) * (bits / 64 + 1)); z->d[bits / 64] = (L)1 << (bits % 64); z->n = bits / 64 + 1; }
static void keep(num *o, const big *z) { int n = len(z->n); if (n > N) { far = 1; o->n = 0; return; } o->n = z->n; memcpy(o->d, z->d, sizeof(L) * n); }
static void quotient(big *z, int bits, int upwards) {                                        /* z = z / 2^bits, downwards or upwards */
  int n = len(z->n), minus = z->n < 0, w = bits / 64, s = bits % 64, rest = 0; if (!n) return;
  for (int i = 0; i < w && i < n; i++) rest |= z->d[i] != 0;
  if (w < n) rest |= s && (z->d[w] << (64 - s)) != 0;
  int m = n > w ? n - w : 0; for (int i = 0; i < m; i++) z->d[i] = s ? z->d[i + w] >> s | (i + w + 1 < n ? z->d[i + w + 1] << (64 - s) : 0) : z->d[i + w];
  while (m && !z->d[m - 1]) m--;
  z->n = minus ? -m : m; if (rest && minus != upwards) { L u = 1; plus(z, minus ? -1 : 1, &u); }
}
static void divide(big *q, big *r, const big *a, const big *b) {                             /* a, b without sign, b not 0: a = q b + r (Knuth, The Art of Computer Programming 2, 4.3.1, algorithm D) */
  int na = len(a->n), nb = len(b->n); if (compare(a->d, na, b->d, nb) < 0) { big t = *a; t.n = na; *r = t; q->n = 0; return; }
  L u[W + 1], v[W]; int s = __builtin_clzll(b->d[nb - 1]), m = na - nb; big t;
  for (int i = nb - 1; i >= 0; i--) v[i] = b->d[i] << s | (s && i ? b->d[i - 1] >> (64 - s) : 0);
  u[na] = s ? a->d[na - 1] >> (64 - s) : 0; for (int i = na - 1; i >= 0; i--) u[i] = a->d[i] << s | (s && i ? a->d[i - 1] >> (64 - s) : 0);
  for (int j = m; j >= 0; j--) { D x = (D)u[j + nb] << 64 | u[j + nb - 1], g, h; if (u[j + nb] >= v[nb - 1]) { g = ~(L)0; h = x - g * v[nb - 1]; } else { g = x / v[nb - 1]; h = x % v[nb - 1]; }
    while (nb > 1 && !(h >> 64) && (D)(L)g * v[nb - 2] > (h << 64 | u[j + nb - 2])) { g--; h += v[nb - 1]; }
    L c = 0, b0 = 0; for (int i = 0; i < nb; i++) { D p = (D)(L)g * v[i] + c; c = (L)(p >> 64); L y = u[i + j], w = y - (L)p, e = y < (L)p; u[i + j] = w - b0; b0 = e | (w < b0); }
    L y = u[j + nb], w = y - c, e = y < c; u[j + nb] = w - b0; b0 = e | (w < b0);
    if (b0) { g--; c = 0; for (int i = 0; i < nb; i++) { D p = (D)u[i + j] + v[i] + c; u[i + j] = (L)p; c = (L)(p >> 64); } u[j + nb] += c; }
    t.d[j] = (L)g; }
  int n = m + 1; while (n && !t.d[n - 1]) n--;
  t.n = n; for (int i = 0; i < nb; i++) r->d[i] = u[i] >> s | (s ? u[i + 1] << (64 - s) : 0);
  n = nb; while (n && !r->d[n - 1]) n--;
  r->n = n; q->n = t.n; memcpy(q->d, t.d, sizeof(L) * t.n);
}
static void quotientof(big *o, const big *a, const big *b, int upwards) { int minus = a->n < 0; big q, r; divide(&q, &r, a, b); L u = 1; if (r.n && minus != upwards) plus(&q, 1, &u); o->n = minus ? -q.n : q.n; memcpy(o->d, q.d, sizeof(L) * len(q.n)); }     /* b > 0 */
static void root(big *o, const big *n) {                                                     /* the whole part of the square root, 0 for n <= 0 */
  if (n->n <= 0) { o->n = 0; return; }
  int bits = 64 * (int)n->n - __builtin_clzll(n->d[n->n - 1]); big x, y, r; one(&x, bits / 2 + 1);
  for (;;) { divide(&y, &r, n, &x); plus(&y, x.n, x.d); quotient(&y, 1, 0); if (compare(y.d, len(y.n), x.d, len(x.n)) >= 0) { *o = x; return; } x = y; }
}
/* the polynomials */
static void measure(sizes *z, const form *a, const box *X) {
  big s; s.n = 0; for (int t = 0; t < X->k; t++) plussize(&s, &a->l[t], X->h[t].n, X->h[t].d);
  quotient(&s, 80, 1); keep(&z->a, &s); z->all.n = 0; plus(&z->all, s.n, s.d); s.n = 0; for (int j = 0; j < Q; j++) plussize(&s, &a->q[j], X->hh[j].n, X->hh[j].d);
  quotient(&s, 160, 1); keep(&z->b, &s); plus(&z->all, s.n, s.d); plus(&z->all, a->e.n, a->e.d);
}
static void size(big *z, const form *a, const box *X) { sizes s; measure(&s, a, X); plus(z, len(a->c.n), a->c.d); plus(z, s.all.n, s.all.d); }              /* z += mag(a) */
static void constant(pair *o, const big *re, const big *im) { memset(o, 0, sizeof *o); if (re) keep(&o->r.c, re); if (im) keep(&o->i.c, im); }
static void sum(num *o, const num *a, const num *b, int sign) { if (!b->n) { copy(o, a, 1); return; } if (!a->n) { copy(o, b, sign); return; } big z; set(&z, a); plus(&z, sign * b->n, b->d); keep(o, &z); }
static void both(form *o, const form *a, const form *b, int sign) { sum(&o->c, &a->c, &b->c, sign); for (int t = 0; t < K; t++) sum(&o->l[t], &a->l[t], &b->l[t], sign); for (int j = 0; j < Q; j++) sum(&o->q[j], &a->q[j], &b->q[j], sign); sum(&o->e, &a->e, &b->e, 1); }
static void again(form *o, const form *a, int sign) { if (o == a && sign > 0) return; copy(&o->c, &a->c, sign); for (int t = 0; t < K; t++) copy(&o->l[t], &a->l[t], sign); for (int j = 0; j < Q; j++) copy(&o->q[j], &a->q[j], sign); copy(&o->e, &a->e, 1); }      /* a or -a */
static void tmul(form *o, const form *a, const form *b, const sizes *A, const sizes *B, const box *X) {
  big z, y; z.n = 0; plusproduct(&z, &a->c, &b->c); quotient(&z, 80, 0); keep(&o->c, &z);
  for (int t = 0; t < K; t++) { if (t >= X->k) { o->l[t].n = 0; continue; } z.n = 0; plusproduct(&z, &a->c, &b->l[t]); plusproduct(&z, &b->c, &a->l[t]); quotient(&z, 80, 0); keep(&o->l[t], &z); }
  for (int j = 0; j < Q; j++) { int s = S[j], t = T[j]; if (t >= X->k) { o->q[j].n = 0; continue; }
    z.n = 0; plusproduct(&z, &a->c, &b->q[j]); plusproduct(&z, &b->c, &a->q[j]); plusproduct(&z, &a->l[s], &b->l[t]); if (s != t) plusproduct(&z, &a->l[t], &b->l[s]); quotient(&z, 80, 0); keep(&o->q[j], &z); }
  times(&z, A->all.d, len(A->all.n), B->all.d, len(B->all.n)); times(&y, A->a.d, len(A->a.n), B->a.d, len(B->a.n)); plus(&z, -y.n, y.d); plussize(&z, &a->c, b->e.n, b->e.d); plussize(&z, &b->c, a->e.n, a->e.d);
  L u = 1; quotient(&z, 80, 1); plus(&z, 1, &u); plus(&z, X->sums.n, X->sums.d); keep(&o->e, &z);
}
static void cmul(pair *o, const pair *z, const pair *w, const box *X) {
  sizes zr, zi, wr, wi; form a, b, c, d; measure(&zr, &z->r, X); measure(&zi, &z->i, X); measure(&wr, &w->r, X); measure(&wi, &w->i, X);
  tmul(&a, &z->r, &w->r, &zr, &wr, X); tmul(&b, &z->i, &w->i, &zi, &wi, X); tmul(&c, &z->r, &w->i, &zr, &wi, X); tmul(&d, &z->i, &w->r, &zi, &wr, X); both(&o->r, &a, &b, -1); both(&o->i, &c, &d, 1);
}
static void centre(big *re, big *im, const pair *z) {                                        /* rcen: the numbers over 2^80 nearest to 1 / centre, downwards */
  big a, b, d, p; set(&a, &z->r.c); set(&b, &z->i.c); product(&d, &a, &a); product(&p, &b, &b); plus(&d, p.n, p.d); if (!d.n) { re->n = im->n = 0; return; }
  one(&p, 160); product(&a, &a, &p); product(&b, &b, &p); b.n = -b.n; quotientof(re, &a, &d, 0); quotientof(im, &b, &d, 0);
}
static int defect(pair *d, big *rho, const pair *z, const big *re, const big *im, const box *X) {      /* cdef and cdefmag; answers whether rho < 2^80 */
  pair c, unit, t; big u; one(&u, 80); constant(&c, re, im); constant(&unit, &u, 0); cmul(&t, z, &c, X); both(&d->r, &unit.r, &t.r, -1); both(&d->i, &unit.i, &t.i, -1); rho->n = 0; size(rho, &d->r, X); size(rho, &d->i, X);
  return !far && compare(rho->d, len(rho->n), u.d, len(u.n)) < 0;
}
static void wider(pair *o, const big *e) { big z; L u = 1; form *f[2] = {&o->r, &o->i}; for (int i = 0; i < 2; i++) { set(&z, &f[i]->e); plus(&z, e->n, e->d); plus(&z, 1, &u); keep(&f[i]->e, &z); } }
static int reciprocal(pair *o, const pair *z, const box *X) {                                /* crecip */
  big re, im, rho, u, s, e; pair d, c, unit, t; centre(&re, &im, z); if (!defect(&d, &rho, z, &re, &im, X)) return 0;
  one(&u, 80); constant(&c, &re, &im); constant(&unit, &u, 0); both(&t.r, &unit.r, &d.r, 1); both(&t.i, &unit.i, &d.i, 1); cmul(o, &c, &t, X);
  s.n = 0; plus(&s, len(re.n), re.d); plus(&s, len(im.n), im.d); product(&e, &s, &rho); product(&e, &e, &rho); s = u; plus(&s, -rho.n, rho.d); product(&s, &s, &u); quotientof(&e, &e, &s, 1); wider(o, &e); return 1;
}
static int sign(const form *a, const box *X) {                                               /* bit 0: larger than 0 on the whole box, bit 1: smaller */
  sizes s; big z; measure(&s, a, X); set(&z, &a->c); plus(&z, -s.all.n, s.all.d); int f = z.n > 0; set(&z, &a->c); plus(&z, s.all.n, s.all.d); return f | (z.n < 0) << 1;
}
static int squareroot(pair *o, const pair *z, const box *X) {                                /* csqrtT */
  big a, b, n, p, re, im, m, u, v, rho, x, y; pair two, c, d, t, inv; set(&a, &z->r.c); set(&b, &z->i.c); product(&n, &a, &a); product(&p, &b, &b); plus(&n, p.n, p.d); root(&n, &n); one(&u, 80);
  p = n; plus(&p, a.n, a.d); product(&p, &p, &u); quotient(&p, 1, 0); root(&re, &p); p = n; plus(&p, -a.n, a.d); product(&p, &p, &u); quotient(&p, 1, 0); root(&im, &p); m = re; plus(&m, im.n, im.d); quotient(&m, 1, 0); if (b.n < 0) im.n = -im.n;
  x = re; plus(&x, re.n, re.d); y = im; plus(&y, im.n, im.d); constant(&two, &x, &y); centre(&u, &v, &two); if (!defect(&d, &rho, &two, &u, &v, X) || m.n <= 0) return 0;
  constant(&c, &re, &im); cmul(&t, &c, &c, X); both(&d.r, &z->r, &t.r, -1); both(&d.i, &z->i, &t.i, -1); if (!reciprocal(&inv, &two, X)) return 0;
  cmul(&t, &d, &inv, X); both(&o->r, &c.r, &t.r, 1); both(&o->i, &c.i, &t.i, 1); x.n = 0; size(&x, &d.r, X); size(&x, &d.i, X); product(&x, &x, &x); one(&u, 160); product(&x, &x, &u); product(&y, &m, &m); product(&y, &y, &m); plus(&y, y.n, y.d);
  quotientof(&x, &x, &y, 1); wider(o, &x); return sign(&o->r, X) & 1;
}
/* steps: slot, kind (0 a formula, 1 a reciprocal, 2 a square root), first and last + 1 of its operations (of a formula) or the slot of its argument, first and last + 1 of the slots that must stand.
   operations: 0 slot, 1 constant, 2 minus, 3 conjugate, 4 sum, 5 difference, 6 product.  state: 1 the slot stands.  signs: bits 0 to 3, real part > 0, < 0, imaginary part > 0, < 0 on the whole box */
int tail(int n, const int32_t *steps, const int32_t *reads, const int32_t *ops, const pair *pool, int k, const num *h, pair *env, uint8_t *state, uint8_t *signs) {
  static box X; static pair stack[DEPTH]; const pair *top[DEPTH]; big z; L u = 1; X.k = k; X.sums.n = 0; far = 0; if (k < 1 || k > K) return -1;
  for (int t = 0; t < K; t++) { if (t < k) X.h[t] = h[t]; else X.h[t].n = 0; if (X.h[t].n < 0) return -1; if (t < k) { set(&z, &X.h[t]); quotient(&z, 80, 1); plus(&X.sums, z.n, z.d); plus(&X.sums, 1, &u); } }
  for (int j = 0; j < Q; j++) { times(&X.hh[j], X.h[S[j]].d, len(X.h[S[j]].n), X.h[T[j]].d, len(X.h[T[j]].n)); if (T[j] < k) { z = X.hh[j]; quotient(&z, 160, 1); plus(&X.sums, z.n, z.d); plus(&X.sums, 1, &u); } }
  for (int i = 0; i < n; i++, steps += 6) { pair *o = env + steps[0]; int stands = 1; for (int v = steps[4]; v < steps[5]; v++) stands &= state[reads[v]];
    state[steps[0]] = 0; if (!stands) continue;
    if (steps[1] == 1) stands = reciprocal(o, env + steps[2], &X); else if (steps[1] == 2) stands = squareroot(o, env + steps[2], &X);
    else { int d = 0; for (const int32_t *p = ops + 2 * steps[2]; p < ops + 2 * steps[3]; p += 2) { if (d >= DEPTH) return -1;
        if (p[0] == 0) top[d++] = env + p[1]; else if (p[0] == 1) top[d++] = pool + p[1];
        else if (p[0] == 2) { pair *s = stack + d - 1; const pair *a = top[d - 1]; again(&s->r, &a->r, -1); again(&s->i, &a->i, -1); top[d - 1] = s; }
        else if (p[0] == 3) { pair *s = stack + d - 1; const pair *a = top[d - 1]; again(&s->r, &a->r, 1); again(&s->i, &a->i, -1); top[d - 1] = s; }
        else { d--; pair *s = stack + d - 1; const pair *a = top[d - 1], *b = top[d]; if (p[0] == 6) cmul(s, a, b, &X); else { both(&s->r, &a->r, &b->r, p[0] == 4 ? 1 : -1); both(&s->i, &a->i, &b->i, p[0] == 4 ? 1 : -1); } top[d - 1] = s; } }
      again(&o->r, &top[0]->r, 1); again(&o->i, &top[0]->i, 1); }
    if (far) return -1;
    if (stands) { state[steps[0]] = 1; signs[steps[0]] = sign(&o->r, &X) | sign(&o->i, &X) << 2; if (far) return -1; } }
  return 0;
}
int bytes(void) { return (int)sizeof(pair); }
