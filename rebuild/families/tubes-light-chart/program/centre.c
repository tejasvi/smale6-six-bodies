/* centre.c : for speed only.  The seven centre polynomials of a certificate by the same Newton steps as newton.py, the same whole numbers.
   A polynomial in three variables has whole coefficients of 192 bits in front of its terms of degree at most D, in the order of polynomials.monos.
   A product keeps the terms of degree at most D and cuts the last 64 bits off each coefficient, downwards; the packed numbers of polynomials.py do the same.
   If a number could become too large for 192 bits, the function answers 1 and the caller takes the slow way.
   cc -O2 -shared -fPIC -o centre.so centre.c */
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128; typedef uint64_t u64; typedef int64_t i64;
enum { TERMS = 84, UNKNOWNS = 7 };
typedef struct { u64 l[3]; } num;
typedef struct { num c[TERMS]; double size; } pol;      /* size: a bound of the sum of all absolute values */
typedef struct { pol r, i; } cpol;
static int place[TERMS][TERMS], count[8], degree[TERMS], ready, large; static const double LIMIT = 0x1p189;

static void prepare(void) {
  int t[TERMS][3], n = 0;
  for (int d = 0; d <= 6; d++) { for (int i = 0; i <= d; i++) for (int j = 0; j <= i; j++) { t[n][0] = d - i; t[n][1] = i - j; t[n][2] = j; degree[n++] = d; } count[d] = n; }
  for (int x = 0; x < TERMS; x++) for (int y = 0; y < TERMS; y++) if (degree[x] + degree[y] <= 6) {
    int c = t[x][2] + t[y][2], i = t[x][1] + t[y][1] + c, d = degree[x] + degree[y]; place[x][y] = d * (d + 1) * (d + 2) / 6 + i * (i + 1) / 2 + c; }
  ready = 1;
}
static inline void plus(num *z, const num *x, const num *y) { u128 s = (u128)x->l[0] + y->l[0]; u64 a = (u64)s; s = (s >> 64) + x->l[1] + y->l[1]; z->l[2] = (u64)(s >> 64) + x->l[2] + y->l[2]; z->l[1] = (u64)s; z->l[0] = a; }
static inline num negative(const num *x) { num z; u128 s = (u128)~x->l[0] + 1; z.l[0] = (u64)s; s = (s >> 64) + (u64)~x->l[1]; z.l[1] = (u64)s; z.l[2] = (u64)(s >> 64) + ~x->l[2]; return z; }
static inline void minus(num *z, const num *x, const num *y) { num n = negative(y); plus(z, x, &n); }
static inline void addproduct(num *z, const num *x, const num *y) {
  u128 p = (u128)x->l[0] * y->l[0], q = (u128)x->l[0] * y->l[1], r = (u128)x->l[1] * y->l[0]; u64 top = x->l[0] * y->l[2] + x->l[1] * y->l[1] + x->l[2] * y->l[0];
  u128 s = (u128)z->l[0] + (u64)p; z->l[0] = (u64)s; s = (s >> 64) + z->l[1] + (u64)(p >> 64) + (u64)q + (u64)r; z->l[1] = (u64)s; z->l[2] += (u64)(s >> 64) + (u64)(q >> 64) + (u64)(r >> 64) + top;
}
static double absolute(const num *x) { num n = (i64)x->l[2] < 0 ? negative(x) : *x; return (double)n.l[0] + (double)n.l[1] * 0x1p64 + (double)n.l[2] * 0x1p128; }
static int zero(const num *x) { return !(x->l[0] | x->l[1] | x->l[2]); }
static void bound(pol *z, double s) { z->size = s; if (!(s < LIMIT)) large = 1; }
static void add(pol *z, const pol *x, const pol *y, int n) { for (int k = 0; k < n; k++) plus(&z->c[k], &x->c[k], &y->c[k]); bound(z, x->size + y->size); }
static void sub(pol *z, const pol *x, const pol *y, int n) { for (int k = 0; k < n; k++) minus(&z->c[k], &x->c[k], &y->c[k]); bound(z, x->size + y->size); }
static num small(i64 v) { num z = {{(u64)v, v < 0 ? ~(u64)0 : 0, v < 0 ? ~(u64)0 : 0}}; return z; }
static void scale(pol *z, i64 v, const pol *x, int n) { num f = small(v); memset(z, 0, sizeof *z); for (int k = 0; k < n; k++) addproduct(&z->c[k], &x->c[k], &f); bound(z, x->size * (v < 0 ? -(double)v : (double)v)); }
static void product(pol *z, const pol *x, const pol *y, int D) {           /* terms up to degree D, each coefficient cut downwards by 64 bits */
  num s[TERMS]; memset(s, 0, sizeof s);
  for (int a = 0; a < count[D]; a++) if (!zero(&x->c[a])) { int m = count[D - degree[a]]; for (int b = 0; b < m; b++) addproduct(&s[place[a][b]], &x->c[a], &y->c[b]); }
  for (int k = 0; k < count[D]; k++) { z->c[k].l[0] = s[k].l[1]; z->c[k].l[1] = s[k].l[2]; z->c[k].l[2] = (i64)s[k].l[2] < 0 ? ~(u64)0 : 0; }
}
static void norm(pol *x, int n) { double s = 0; for (int k = 0; k < n; k++) s += absolute(&x->c[k]); bound(x, s); }
static void times(cpol *z, const cpol *x, const cpol *y, int D) {
  static pol s, t, u, v; int n = count[D]; if (!(2 * ((x->r.size + x->i.size) * (y->r.size + y->i.size)) < LIMIT)) large = 1;
  add(&s, &x->r, &x->i, n); product(&t, &y->r, &s, D); add(&s, &y->r, &y->i, n); product(&u, &x->i, &s, D); sub(&s, &y->i, &y->r, n); product(&v, &x->r, &s, D);
  for (int k = 0; k < n; k++) { minus(&z->r.c[k], &t.c[k], &u.c[k]); plus(&z->i.c[k], &t.c[k], &v.c[k]); }
  norm(&z->r, n); norm(&z->i, n);
}
static cpol X[UNKNOWNS], N[UNKNOWNS], R[256], F, S, Y;
/* prog: four numbers a line (kind of the step and its numbers); out: the lines of the seven equations; box: centres and half widths of the three variables; x0, y0: start values, real and imaginary part one after the other.
   These numbers and the answer (7 x 2 x 84) have 24 bytes each, lowest first, two's complement.  The answer 0 means that all went well. */
int centre(int lines, const int64_t *prog, const int32_t *out, int cd, const num *box, const num *x0, const num *y0, num *answer) {
  static pol u, v; if (!ready) prepare();
  if (lines > 256 || cd < 1 || cd > 6) return 2;
  large = 0; memset(X, 0, sizeof X);
  for (int a = 0; a < UNKNOWNS; a++) { X[a].r.c[0] = x0[2 * a]; X[a].i.c[0] = x0[2 * a + 1]; norm(&X[a].r, 1); norm(&X[a].i, 1); }
  for (int D = 1; D <= cd; D++) {
    int n = count[D];
    for (int s = 0; s < lines; s++) {
      const int64_t *p = prog + 4 * s; char k = (char)p[0]; cpol *z = &R[s]; memset(z, 0, sizeof *z);
      if (k != 'v' && k != 'c' && (p[1] < 0 || p[1] >= s)) return 2;
      if ((k == 'a' || k == 's' || k == 'm') && (p[2] < 0 || p[2] >= s)) return 2;
      const cpol *A = &R[k == 'v' || k == 'c' ? 0 : p[1]], *B = &R[k == 'a' || k == 's' || k == 'm' ? p[2] : 0];
      if (k == 'v') { if (p[1] < 0 || p[1] >= 3 + UNKNOWNS) return 2; if (p[1] < 3) { z->r.c[0] = box[p[1]]; z->r.c[1 + p[1]] = box[3 + p[1]]; norm(&z->r, n); } else *z = X[p[1] - 3]; }
      else if (k == 'c') for (int e = 0; e < 2; e++) { pol *q = e ? &z->i : &z->r; num w = small(p[1 + e]); q->c[0].l[1] = w.l[0]; q->c[0].l[2] = w.l[1]; norm(q, 1); }
      else if (k == 'a') { add(&z->r, &A->r, &B->r, n); add(&z->i, &A->i, &B->i, n); }
      else if (k == 's') { sub(&z->r, &A->r, &B->r, n); sub(&z->i, &A->i, &B->i, n); }
      else if (k == 'm') times(z, A, B, D);
      else if (k == 'p') { if (p[2] < 2) return 2; *z = *A; for (int m = 1; m < p[2]; m++) times(z, z, A, D); }
      else if (k == 'k') { scale(&u, p[2], &A->r, n); scale(&v, p[3], &A->i, n); sub(&z->r, &u, &v, n); scale(&u, p[2], &A->i, n); scale(&v, p[3], &A->r, n); add(&z->i, &u, &v, n); }
      else return 2;
    }
    for (int a = 0; a < UNKNOWNS; a++) {
      memset(&S, 0, sizeof S);
      for (int j = 0; j < UNKNOWNS; j++) { const num *w = y0 + 2 * (UNKNOWNS * a + j); memset(&Y, 0, sizeof Y); Y.r.c[0] = w[0]; Y.i.c[0] = w[1]; norm(&Y.r, 1); norm(&Y.i, 1); times(&F, &Y, &R[out[j]], D); add(&S.r, &S.r, &F.r, n); add(&S.i, &S.i, &F.i, n); }
      N[a] = X[a]; sub(&N[a].r, &X[a].r, &S.r, n); sub(&N[a].i, &X[a].i, &S.i, n);
    }
    memcpy(X, N, sizeof X); if (large) return 1;
  }
  for (int a = 0; a < UNKNOWNS; a++) { memcpy(answer + TERMS * 2 * a, X[a].r.c, sizeof X[a].r.c); memcpy(answer + TERMS * (2 * a + 1), X[a].i.c, sizeof X[a].i.c); }
  return 0;
}
