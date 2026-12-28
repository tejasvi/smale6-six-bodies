/* base.h: unpacked arithmetic of the planner of cell 40: polynomials with 35 kept slots as signed coefficients, size digits, scalars as _BitInt */
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#include <stdio.h>
#include <lean/lean.h>
#include "bn.h"
#define KN 35
#define EACH for (int i = 0; i < KN; i++)
typedef struct { i64 c[KN]; } P;
typedef struct { i128 c[KN]; } W;
typedef struct { u128 d[5]; } M;
typedef M M2;
typedef struct { u128 c[KN]; } A;
static const unsigned char POS[KN] = {0, 30, 35, 37, 43, 60, 65, 67, 70, 72, 73, 74, 78, 80, 86, 90, 95, 97, 100, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 115, 116, 117, 121, 123, 129};
static const unsigned char DEG[KN] = {0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3};
/* slots without the disc variable (KR of L35S.sgI) */
static const unsigned char ISR[KN] = {0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0};
#define RDM18 0x8fffffull
#define RDM26 0x8fffffffull
#define RDM28 0x23fffffffull
#define RDM30 0x8ffffffffull
#define RDM32 0x23ffffffffull
#define RDM36 0x23fffffffffull
#define SATB 100
static inline u128 sat(u128 x) { return x >> SATB ? ((u128)1 << SATB) - 1 : x; }
static inline u128 c60(u128 x) { return x >> 60 ? ((u128)1 << 60) : x; }
static void mmul(M2 *o, const M *x, const M *y) {
  u64 a[5], b[5]; for (int i = 0; i < 5; i++) { a[i] = (u64)c60(x->d[i]); b[i] = (u64)c60(y->d[i]); }
  M2 r; for (int k = 0; k < 5; k++) r.d[k] = 0;
  for (int i = 0; i < 5; i++) for (int j = 0; j < 5; j++) r.d[i + j < 4 ? i + j : 4] += (u128)a[i] * b[j];
  *o = r;
}
/* pairs of kept slots whose sum is a kept slot */
typedef struct { unsigned char j[KN], k[KN]; int n; } PR;
static PR PRS[KN]; static int NPAIR;
static void init_pairs(void) { if (NPAIR) return; signed char ix[260]; memset(ix, -1, sizeof ix); EACH ix[POS[i]] = (signed char)i; for (int i = 0; i < KN; i++) { PRS[i].n = 0; for (int j = 0; j < KN; j++) if (POS[i] + POS[j] < 130 && ix[POS[i] + POS[j]] >= 0) { PRS[i].j[PRS[i].n] = (unsigned char)j; PRS[i].k[PRS[i].n++] = (unsigned char)ix[POS[i] + POS[j]]; NPAIR++; } } }
static void pmul(W *o, const P *x, const P *y) {
  W r; memset(&r, 0, sizeof r);
  for (int i = 0; i < KN; i++) { i64 a = x->c[i]; if (!a) continue; const PR *p = &PRS[i]; for (int q = 0; q < p->n; q++) r.c[p->k[q]] += (i128)a * y->c[p->j[q]]; }
  *o = r;
}
static inline u128 aoff(i64 t) { return t >= 0 ? (u128)t : (u128)(-(i128)t - 1); }                       /* ab (ba x): |t|, one less for negative t */
static inline u128 mxs(u128 u, u128 v) { return 16 * v + 7 * u + (u > v ? 9 * (u - v) : 0); }
static void mxA(A *o, const A *u, const A *v) { EACH o->c[i] = mxs(u->c[i], v->c[i]); }
static void rswd(M *o, const P *a, const P *b, const M *m) {                                               /* rs (wd a b) m */
  u128 s[4] = {0, 0, 0, 0}; EACH s[DEG[i]] += mxs(aoff(a->c[i]), aoff(b->c[i])); M r; for (int k = 0; k < 4; k++) r.d[k] = sat((s[k] + 0x33f) >> 4); r.d[4] = 51 + m->d[4]; *o = r;
}
static inline N czp(i64 c) { return N((u64)(c + 549755813888ll) & 1099511627775ull); }
static inline N off0(i64 c) { return (N)(u128)(((i128)1 << 79) + c); }
static inline N tmM(const M *m) { return (N)(m->d[0] + m->d[1] + m->d[2] + m->d[3] + m->d[4]); }
static inline N otM(const M *m) { return (N)(m->d[1] + m->d[2] + m->d[3] + m->d[4]); }
static inline N sgI(const A *v, const A *w, const M *m) { u128 s = 0; for (int i = 1; i < KN; i++) s += ISR[i] ? 16 * v->c[i] : w->c[i]; return N(s) + N(16) * N(m->d[4]) + N(805); }
static inline int t1sA(const A *a, const A *b, u128 m4) { u128 s = 0; for (int i = 1; i < KN; i++) s += mxs(a->c[i], b->c[i]); N E = N(s) + N(16) * N(m4) + N(805), x = N(a->c[0]), y = N(b->c[0]); return E * E + N(1) <= N(256) * (x * x + y * y); }
#ifdef CMP
static void dP(FILE *f, const char *n, const P *p) { fprintf(f, "%s P", n); EACH fprintf(f, " %lld", (long long)p->c[i]); fputc('\n', f); }
static void d128(FILE *f, u128 v) { fprintf(f, " %llx:%016llx", (unsigned long long)(v >> 64), (unsigned long long)v); }
static void dW(FILE *f, const char *n, const W *p) { fprintf(f, "%s W", n); EACH d128(f, (u128)p->c[i]); fputc('\n', f); }
static void dA(FILE *f, const char *n, const A *p) { fprintf(f, "%s A", n); EACH d128(f, p->c[i]); fputc('\n', f); }
static void dO(FILE *f, const char *n, const P *p) { fprintf(f, "%s O", n); EACH fprintf(f, " %lld", (long long)p->c[i]); fputc('\n', f); }
static void dM(FILE *f, const char *n, const M *p) { fprintf(f, "%s M", n); for (int i = 0; i < 5; i++) d128(f, p->d[i]); fputc('\n', f); }
static void dN(FILE *f, const char *n, const N *p) { fprintf(f, "%s N ", n); if (!p->n) fputc('0', f); for (int k = p->n - 1; k >= 0; k--) fprintf(f, k == p->n - 1 ? "%llx" : "%016llx", (unsigned long long)p->l[k]); fputc('\n', f); }
static void dB(FILE *f, const char *n, const int *p) { fprintf(f, "%s B %d\n", n, *p); }
#endif
