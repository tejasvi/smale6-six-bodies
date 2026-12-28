/* whole_numbers.c: the functions for long whole numbers that kpcore uses, with the names and the memory form of the library GMP (sign in the size, 64-bit limbs, lowest first), so that GMP itself is not needed.
   Everything is exact; mpz_get_d and mpz_set_d cut towards zero as GMP does. */
#include <stdlib.h>
#include <string.h>
#include <math.h>
#ifndef P
#define P(x) __gmpz_##x
#endif
typedef unsigned long L; typedef unsigned __int128 LL; typedef struct { int a, n; L *d; } Z;
#define N(x) ((x)->n < 0 ? -(x)->n : (x)->n)
static void room(Z *r, int n) { if (r->a < n) { r->d = realloc(r->d, n * sizeof(L)); if (!r->d) abort(); r->a = n; } }
static void put(Z *r, const L *t, int n, int neg) { while (n && !t[n - 1]) n--; room(r, n); if (n) memmove(r->d, t, n * sizeof(L)); r->n = neg ? -n : n; }
static int cmpabs(const L *a, int n, const L *b, int m) { if (n != m) return n < m ? -1 : 1; while (n--) if (a[n] != b[n]) return a[n] < b[n] ? -1 : 1; return 0; }
static void sum(Z *r, const L *a, int na, int sa, const L *b, int nb, int sb) {          /* a + b with signs sa, sb (1 = negative) */
  int m = (na > nb ? na : nb) + 1; L t[m];
  if (sa == sb) { L c = 0; for (int i = 0; i < m; i++) { LL s = (LL)(i < na ? a[i] : 0) + (i < nb ? b[i] : 0) + c; t[i] = (L)s; c = (L)(s >> 64); } put(r, t, m, sa); return; }
  int k = cmpabs(a, na, b, nb); if (!k) { r->n = 0; return; } if (k < 0) { const L *p = a; a = b; b = p; int q = na; na = nb; nb = q; sa = sb; }
  L c = 0; for (int i = 0; i < na; i++) { L y = i < nb ? b[i] : 0, x = a[i], d = x - y, e = d - c; c = (x < y) | (d < c); t[i] = e; } put(r, t, na, sa);
}
static int product(L *t, const L *a, int na, const L *b, int nb) { memset(t, 0, (na + nb) * sizeof(L)); for (int i = 0; i < na; i++) { L c = 0; for (int j = 0; j < nb; j++) { LL s = (LL)a[i] * b[j] + t[i + j] + c; t[i + j] = (L)s; c = (L)(s >> 64); } t[i + nb] = c; } int n = na + nb; while (n && !t[n - 1]) n--; return n; }
void P(init)(Z *r) { r->a = r->n = 0; r->d = 0; }
void P(clear)(Z *r) { free(r->d); r->d = 0; r->a = r->n = 0; }
void P(set)(Z *r, const Z *a) { if (r != a) { room(r, N(a)); if (a->n) memcpy(r->d, a->d, N(a) * sizeof(L)); r->n = a->n; } }
void P(init_set)(Z *r, const Z *a) { P(init)(r); P(set)(r, a); }
void P(set_ui)(Z *r, L v) { room(r, 1); r->d[0] = v; r->n = v != 0; }
void P(add)(Z *r, const Z *a, const Z *b) { sum(r, a->d, N(a), a->n < 0, b->d, N(b), b->n < 0); }
void P(sub)(Z *r, const Z *a, const Z *b) { sum(r, a->d, N(a), a->n < 0, b->d, N(b), b->n > 0); }
void P(add_ui)(Z *r, const Z *a, L v) { sum(r, a->d, N(a), a->n < 0, &v, v != 0, 0); }
void P(mul)(Z *r, const Z *a, const Z *b) { if (!a->n || !b->n) { r->n = 0; return; } L t[N(a) + N(b)]; int n = product(t, a->d, N(a), b->d, N(b)); put(r, t, n, (a->n < 0) != (b->n < 0)); }
void P(addmul)(Z *r, const Z *a, const Z *b) { if (!a->n || !b->n) return; L t[N(a) + N(b)]; int n = product(t, a->d, N(a), b->d, N(b)); sum(r, r->d, N(r), r->n < 0, t, n, (a->n < 0) != (b->n < 0)); }
void P(submul)(Z *r, const Z *a, const Z *b) { if (!a->n || !b->n) return; L t[N(a) + N(b)]; int n = product(t, a->d, N(a), b->d, N(b)); sum(r, r->d, N(r), r->n < 0, t, n, (a->n < 0) == (b->n < 0)); }
void P(mul_2exp)(Z *r, const Z *a, L b) { int n = N(a), w = b / 64, s = b % 64; if (!n) { r->n = 0; return; } L t[n + w + 1]; memset(t, 0, sizeof t); for (int i = 0; i < n; i++) { t[i + w] |= a->d[i] << s; if (s) t[i + w + 1] |= a->d[i] >> (64 - s); } put(r, t, n + w + 1, a->n < 0); }
static void shift(Z *r, const Z *a, L b, int up) {          /* a / 2^b, magnitude cut; up = 1 for the sign that is rounded away from zero */
  int n = N(a), w = b / 64, s = b % 64, neg = a->n < 0, away = neg == (up == 0), m = n > w ? n - w : 0; L rest = 0, t[m + 1]; for (int i = 0; i < n && i < w; i++) rest |= a->d[i]; if (s && w < n) rest |= a->d[w] << (64 - s);
  for (int i = 0; i < m; i++) t[i] = a->d[i + w] >> s | (s && i + w + 1 < n ? a->d[i + w + 1] << (64 - s) : 0); t[m] = 0; if (away && rest) for (int i = 0; i <= m; i++) if (++t[i]) break; put(r, t, m + 1, neg); }
void P(fdiv_q_2exp)(Z *r, const Z *a, L b) { shift(r, a, b, 0); }          /* down */
void P(cdiv_q_2exp)(Z *r, const Z *a, L b) { shift(r, a, b, 1); }          /* up */
int P(cmp)(const Z *a, const Z *b) { if ((a->n < 0) != (b->n < 0)) return a->n < 0 ? -1 : 1; int k = cmpabs(a->d, N(a), b->d, N(b)); return a->n < 0 ? -k : k; }
double P(get_d)(const Z *a) { int n = N(a); if (!n) return 0; int s = __builtin_clzl(a->d[n - 1]); L m = a->d[n - 1] << s; if (s && n > 1) m |= a->d[n - 2] >> (64 - s); double x = ldexp((double)(m >> 11), 64 * n - s - 53); return a->n < 0 ? -x : x; }
void P(set_d)(Z *r, double x) { int e; double y = trunc(fabs(x)); if (y == 0) { r->n = 0; return; } L m = (L)ldexp(frexp(y, &e), 53); Z t = {1, 1, &m}; if (e >= 53) P(mul_2exp)(r, &t, e - 53); else { m >>= 53 - e; put(r, &m, 1, 0); } if (x < 0) r->n = -r->n; }
int P(set_str)(Z *r, const char *s, int base) { int neg = 0; if (base != 10) abort(); if (*s == '-') neg = 1, s++; if (!*s) return -1; int n = strlen(s) / 19 + 2, k = 0; L t[n]; memset(t, 0, sizeof t); for (; *s; s++) { if (*s < '0' || *s > '9') return -1; L c = *s - '0'; for (int i = 0; i < k; i++) { LL v = (LL)t[i] * 10 + c; t[i] = (L)v; c = (L)(v >> 64); } if (c) t[k++] = c; } put(r, t, k, neg); return 0; }
char *P(get_str)(char *o, int base, const Z *a) { int n = N(a), k = 0; if (base != 10) abort(); L t[n + 1], c[n * 20 / 19 + 2]; if (n) memcpy(t, a->d, n * sizeof(L)); while (n) { L q = 0; for (int i = n; i--;) { LL v = (LL)q << 64 | t[i]; t[i] = (L)(v / 10000000000000000000ul); q = (L)(v % 10000000000000000000ul); } c[k++] = q; while (n && !t[n - 1]) n--; }
  if (!o && !(o = malloc(k * 20 + 3))) abort(); char *p = o; if (a->n < 0) *p++ = '-'; if (!k) *p++ = '0'; for (int i = k; i--;) { char b[21]; int j = 20; b[20] = 0; L q = c[i]; do b[--j] = '0' + q % 10; while (q /= 10); if (i < k - 1) while (j > 1) b[--j] = '0'; memcpy(p, b + j, 20 - j); p += 20 - j; } *p = 0; return o; }
