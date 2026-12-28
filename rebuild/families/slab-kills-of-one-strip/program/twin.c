/* twin.c: the test of slab_writer.py once more in C with GMP, for speed: Taylor models of order 2 in whole numbers with scale 2^80, the first and the second
 * stage and the trees over T and U. Every operation gives the same whole number as the Python program (rounding down, rounding up, exact square roots of integers),
 * so every decision and every literal is the same; the program compares the two when TW_CHECK=1 is set.   cc -O2 -fPIC -shared -o twin.so twin.c -lgmp */
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define SCB 80
#define KMAX 4
#define PMAX 10
#define EPC 1UL

typedef struct TM {
  mpz_t c, e, l[KMAX], Q[PMAX];
  mpz_t la, qa;
  unsigned long ep;
} TM;
typedef struct CTM { TM re, im; } CTM;

static const int PS[PMAX] = {0, 0, 0, 0, 1, 1, 1, 2, 2, 3};
static const int PT[PMAX] = {0, 1, 2, 3, 1, 2, 3, 2, 3, 3};
static const int PL3[6] = {0, 1, 2, 4, 5, 7};
static const int PL2[3] = {0, 1, 4};

typedef struct Ctx {
  int k, np;
  const int *pl;
  mpz_t h[KMAX], hh[PMAX], eadd;
  unsigned long ep;
} Ctx;

static unsigned long g_epoch = 16;
static mpz_t T1, T2, T3, T4, T5;

static void tm_init(TM *a) {
  mpz_init2(a->c, 256); mpz_init2(a->e, 256);
  for (int t = 0; t < KMAX; t++) mpz_init2(a->l[t], 256);
  for (int p = 0; p < PMAX; p++) mpz_init2(a->Q[p], 256);
  mpz_init2(a->la, 256); mpz_init2(a->qa, 256);
  a->ep = 0;
}
static void ctm_init(CTM *z) { tm_init(&z->re); tm_init(&z->im); }

static void tm_zero(TM *a) {
  mpz_set_ui(a->c, 0); mpz_set_ui(a->e, 0);
  for (int t = 0; t < KMAX; t++) mpz_set_ui(a->l[t], 0);
  for (int p = 0; p < PMAX; p++) mpz_set_ui(a->Q[p], 0);
  mpz_set_ui(a->la, 0); mpz_set_ui(a->qa, 0);
  a->ep = EPC;
}
static void tm_copy(TM *r, const TM *a, const Ctx *X) {
  mpz_set(r->c, a->c); mpz_set(r->e, a->e);
  for (int t = 0; t < X->k; t++) mpz_set(r->l[t], a->l[t]);
  for (int i = 0; i < X->np; i++) mpz_set(r->Q[X->pl[i]], a->Q[X->pl[i]]);
  r->ep = 0;
}

static void ctx_set(Ctx *X, int k, mpz_t *h) {
  X->k = k;
  X->np = k == 4 ? 10 : (k == 3 ? 6 : 3);
  static int PL4[10] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9};
  X->pl = k == 4 ? PL4 : (k == 3 ? PL3 : PL2);
  mpz_set_ui(X->eadd, 1);
  for (int t = 0; t < k; t++) {
    mpz_set(X->h[t], h[t]);
    mpz_cdiv_q_2exp(T1, h[t], SCB);
    mpz_add(X->eadd, X->eadd, T1);
    mpz_add_ui(X->eadd, X->eadd, 1);
  }
  for (int i = 0; i < X->np; i++) {
    int p = X->pl[i];
    mpz_mul(X->hh[p], h[PS[p]], h[PT[p]]);
    mpz_cdiv_q_2exp(T1, X->hh[p], 2 * SCB);
    mpz_add(X->eadd, X->eadd, T1);
    mpz_add_ui(X->eadd, X->eadd, 1);
  }
  X->ep = ++g_epoch;
}

static void tm_mag(TM *a, const Ctx *X) {
  if (a->ep == EPC || a->ep == X->ep) return;
  mpz_set_ui(T1, 0);
  for (int t = 0; t < X->k; t++) {
    if (mpz_sgn(a->l[t]) >= 0) mpz_addmul(T1, a->l[t], X->h[t]); else mpz_submul(T1, a->l[t], X->h[t]);
  }
  mpz_cdiv_q_2exp(a->la, T1, SCB);
  mpz_set_ui(T1, 0);
  for (int i = 0; i < X->np; i++) {
    int p = X->pl[i];
    if (mpz_sgn(a->Q[p]) >= 0) mpz_addmul(T1, a->Q[p], X->hh[p]); else mpz_submul(T1, a->Q[p], X->hh[p]);
  }
  mpz_cdiv_q_2exp(a->qa, T1, 2 * SCB);
  a->ep = X->ep;
}

static void tm_add(TM *r, TM *a, TM *b, const Ctx *X) {
  mpz_add(r->c, a->c, b->c);
  for (int t = 0; t < X->k; t++) mpz_add(r->l[t], a->l[t], b->l[t]);
  for (int i = 0; i < X->np; i++) { int p = X->pl[i]; mpz_add(r->Q[p], a->Q[p], b->Q[p]); }
  mpz_add(r->e, a->e, b->e);
  r->ep = 0;
}
static void tm_sub(TM *r, TM *a, TM *b, const Ctx *X) {
  mpz_sub(r->c, a->c, b->c);
  for (int t = 0; t < X->k; t++) mpz_sub(r->l[t], a->l[t], b->l[t]);
  for (int i = 0; i < X->np; i++) { int p = X->pl[i]; mpz_sub(r->Q[p], a->Q[p], b->Q[p]); }
  mpz_add(r->e, a->e, b->e);
  r->ep = 0;
}
static void tm_neg(TM *r, TM *a, const Ctx *X) {
  mpz_neg(r->c, a->c);
  for (int t = 0; t < X->k; t++) mpz_neg(r->l[t], a->l[t]);
  for (int i = 0; i < X->np; i++) { int p = X->pl[i]; mpz_neg(r->Q[p], a->Q[p]); }
  mpz_set(r->e, a->e);
  r->ep = 0;
}

static void tm_mul(TM *r, TM *a, TM *b, const Ctx *X) {
  int k = X->k;
  tm_mag(a, X); tm_mag(b, X);
  mpz_mul(r->c, a->c, b->c);
  mpz_fdiv_q_2exp(r->c, r->c, SCB);
  for (int t = 0; t < k; t++) {
    mpz_mul(T1, a->c, b->l[t]);
    mpz_addmul(T1, b->c, a->l[t]);
    mpz_fdiv_q_2exp(r->l[t], T1, SCB);
  }
  for (int i = 0; i < X->np; i++) {
    int p = X->pl[i], s = PS[p], t = PT[p];
    mpz_mul(T1, a->c, b->Q[p]);
    mpz_addmul(T1, b->c, a->Q[p]);
    mpz_addmul(T1, a->l[s], b->l[t]);
    if (s != t) mpz_addmul(T1, a->l[t], b->l[s]);
    mpz_fdiv_q_2exp(r->Q[p], T1, SCB);
  }

  mpz_abs(T2, a->c); mpz_mul(T1, T2, b->e);
  mpz_abs(T2, b->c); mpz_addmul(T1, T2, a->e);
  mpz_add(T2, a->la, a->qa); mpz_add(T2, T2, a->e);
  mpz_add(T3, b->la, b->qa); mpz_add(T3, T3, b->e);
  mpz_addmul(T1, T2, T3);
  mpz_submul(T1, a->la, b->la);
  mpz_cdiv_q_2exp(r->e, T1, SCB);
  mpz_add(r->e, r->e, X->eadd);
  r->ep = 0;
}

static CTM M1, M2;
static void c_mul(CTM *r, CTM *z, CTM *w, const Ctx *X) {
  tm_mul(&M1.re, &z->re, &w->re, X);
  tm_mul(&M1.im, &z->im, &w->im, X);
  tm_mul(&M2.re, &z->re, &w->im, X);
  tm_mul(&M2.im, &z->im, &w->re, X);
  tm_sub(&r->re, &M1.re, &M1.im, X);
  tm_add(&r->im, &M2.re, &M2.im, X);
}
static void c_add(CTM *r, CTM *z, CTM *w, const Ctx *X) { tm_add(&r->re, &z->re, &w->re, X); tm_add(&r->im, &z->im, &w->im, X); }
static void c_sub(CTM *r, CTM *z, CTM *w, const Ctx *X) { tm_sub(&r->re, &z->re, &w->re, X); tm_sub(&r->im, &z->im, &w->im, X); }
static void c_neg(CTM *r, CTM *z, const Ctx *X) { tm_neg(&r->re, &z->re, X); tm_neg(&r->im, &z->im, X); }
static void c_conj(CTM *r, CTM *z, const Ctx *X) { tm_copy(&r->re, &z->re, X); tm_neg(&r->im, &z->im, X); }
static void c_copy(CTM *r, CTM *z, const Ctx *X) { tm_copy(&r->re, &z->re, X); tm_copy(&r->im, &z->im, X); }
static void c_cst(CTM *r, const mpz_t re, const mpz_t im) {
  tm_zero(&r->re); tm_zero(&r->im);
  mpz_set(r->re.c, re); mpz_set(r->im.c, im);
}

static void tm_dev(mpz_t r, TM *a, const Ctx *X) { tm_mag(a, X); mpz_add(r, a->la, a->qa); mpz_add(r, r, a->e); }
static void tm_magt(mpz_t r, TM *a, const Ctx *X) { tm_dev(r, a, X); if (mpz_sgn(a->c) >= 0) mpz_add(r, r, a->c); else mpz_sub(r, r, a->c); }
static int tposB(TM *a, const Ctx *X) { tm_dev(T4, a, X); return mpz_cmp(T4, a->c) < 0; }
static int tnegB(TM *a, const Ctx *X) { tm_dev(T4, a, X); mpz_add(T4, T4, a->c); return mpz_sgn(T4) < 0; }

static mpz_t SCZ, SC2Z, ZEROZ;

static void rcen(mpz_t Rr, mpz_t Ri, CTM *z) {
  mpz_mul(T1, z->re.c, z->re.c);
  mpz_addmul(T1, z->im.c, z->im.c);
  if (mpz_sgn(T1) == 0) { mpz_set_ui(Rr, 0); mpz_set_ui(Ri, 0); return; }
  mpz_mul_2exp(T2, z->re.c, 2 * SCB);
  mpz_fdiv_q(Rr, T2, T1);
  mpz_mul_2exp(T2, z->im.c, 2 * SCB);
  mpz_neg(T2, T2);
  mpz_fdiv_q(Ri, T2, T1);
}

static CTM R1, R2, R3, R4, R5, R6;
static mpz_t RRr, RRi, RHO, EX, SRr, SRi, S2r, S2i;

static void cdef_rho(CTM *z, mpz_t Rr, mpz_t Ri, mpz_t rho, const Ctx *X) {
  c_cst(&R1, Rr, Ri);
  c_mul(&R3, z, &R1, X);
  c_cst(&R1, SCZ, ZEROZ);
  c_sub(&R2, &R1, &R3, X);
  tm_magt(T5, &R2.re, X);
  mpz_set(rho, T5);
  tm_magt(T5, &R2.im, X);
  mpz_add(rho, rho, T5);
}

static int c_recip(CTM *r, CTM *z, const Ctx *X) {
  rcen(RRr, RRi, z);
  cdef_rho(z, RRr, RRi, RHO, X);
  if (mpz_cmp(RHO, SCZ) >= 0) return 0;

  c_cst(&R1, SCZ, ZEROZ);
  c_add(&R4, &R1, &R2, X);
  c_cst(&R1, RRr, RRi);
  c_mul(r, &R1, &R4, X);

  mpz_abs(T1, RRr); mpz_abs(T2, RRi); mpz_add(T1, T1, T2);
  mpz_mul(T1, T1, RHO); mpz_mul(T1, T1, RHO);
  mpz_sub(T2, SCZ, RHO); mpz_mul_2exp(T2, T2, SCB);
  mpz_cdiv_q(EX, T1, T2);
  mpz_add_ui(EX, EX, 1);
  mpz_add(r->re.e, r->re.e, EX);
  mpz_add(r->im.e, r->im.e, EX);
  r->re.ep = 0; r->im.ep = 0;
  return 1;
}

static void isqrt0(mpz_t r, mpz_t n) { if (mpz_sgn(n) <= 0) mpz_set_ui(r, 0); else mpz_sqrt(r, n); }

static int c_sqrt(CTM *r, CTM *z, const Ctx *X) {
  mpz_t N; mpz_init(N);
  mpz_mul(T1, z->re.c, z->re.c); mpz_addmul(T1, z->im.c, z->im.c);
  isqrt0(N, T1);
  mpz_add(T2, N, z->re.c); mpz_mul_2exp(T2, T2, SCB); mpz_fdiv_q_2exp(T2, T2, 1); isqrt0(SRr, T2);
  mpz_sub(T2, N, z->re.c); mpz_mul_2exp(T2, T2, SCB); mpz_fdiv_q_2exp(T2, T2, 1); isqrt0(SRi, T2);
  if (mpz_sgn(z->im.c) < 0) mpz_neg(SRi, SRi);
  mpz_clear(N);

  mpz_mul_2exp(S2r, SRr, 1); mpz_mul_2exp(S2i, SRi, 1);
  CTM *two = &R5;
  c_cst(two, S2r, S2i);
  rcen(RRr, RRi, two);
  cdef_rho(two, RRr, RRi, RHO, X);
  mpz_abs(T1, SRr); mpz_abs(T2, SRi); mpz_add(T1, T1, T2); mpz_fdiv_q_2exp(T1, T1, 1);
  if (!(mpz_cmp(RHO, SCZ) < 0 && mpz_sgn(T1) > 0)) return 0;
  mpz_t m; mpz_init_set(m, T1);

  c_cst(&R1, SRr, SRi);
  c_cst(&R4, SRr, SRi);
  c_mul(&R3, &R1, &R4, X);
  c_sub(&R6, z, &R3, X);

  CTM INV; ctm_init(&INV);
  int okr = c_recip(&INV, two, X);
  if (!okr) { fprintf(stderr, "tw_v1: csqrtT crecip(two) failed after its guard passed\n"); abort(); }

  c_mul(&R3, &R6, &INV, X);
  c_cst(&R1, SRr, SRi);
  c_add(r, &R1, &R3, X);

  mpz_t D; mpz_init(D);
  tm_magt(T5, &R6.re, X); mpz_set(D, T5);
  tm_magt(T5, &R6.im, X); mpz_add(D, D, T5);
  mpz_mul(T1, D, D); mpz_mul_2exp(T1, T1, 2 * SCB);
  mpz_mul(T2, m, m); mpz_mul(T2, T2, m); mpz_mul_2exp(T2, T2, 1);
  mpz_cdiv_q(EX, T1, T2); mpz_add_ui(EX, EX, 1);
  mpz_add(r->re.e, r->re.e, EX); mpz_add(r->im.e, r->im.e, EX);
  r->re.ep = 0; r->im.ep = 0;
  mpz_clear(D); mpz_clear(m);

  {
    TM *ts[2] = {&INV.re, &INV.im};
    for (int u = 0; u < 2; u++) {
      TM *a = ts[u];
      mpz_clear(a->c); mpz_clear(a->e); mpz_clear(a->la); mpz_clear(a->qa);
      for (int t = 0; t < KMAX; t++) mpz_clear(a->l[t]);
      for (int p = 0; p < PMAX; p++) mpz_clear(a->Q[p]);
    }
  }
  if (!tposB(&r->re, X)) return 0;
  return 1;
}

enum { OP_ADD = 1, OP_SUB, OP_MUL, OP_NEG, OP_CONJ, OP_COPY };
enum { K_CE = 1, K_RCP, K_SQRT };
#define REF_SLOT 0
#define REF_TMP 1
#define REF_CST 2
#define REF_VID 3
#define MKREF(ty, ix) (((ty) << 28) | (ix))
#define REFTY(r) ((r) >> 28)
#define REFIX(r) ((r) & 0x0fffffff)

typedef struct Ins { int op, dst, a, b; } Ins;
typedef struct Step { int kind, slot, arg, nins, ntmp, nreads, res; Ins *ins; int *reads; int nv, resref; int *vids; } Step;
typedef struct VI { int op, a, b; } VI;
typedef struct Prog { int n; Step *st; int maxslot, maxtmp; int nvid, capvid; VI *vi; int *hkey; int hcap; int *slot2step, dupslot, minwrite; } Prog;
typedef struct Form { int ncl; int *len; int **at; } Form;
typedef struct FSet { int n; Form *f; } FSet;

static CTM *g_cst = NULL; static int g_ncst = 0, g_capcst = 0;

static int add_cst(const mpz_t re, const mpz_t im) {
  for (int i = 0; i < g_ncst; i++)
    if (mpz_cmp(g_cst[i].re.c, re) == 0 && mpz_cmp(g_cst[i].im.c, im) == 0) return i;
  if (g_ncst == g_capcst) {
    g_capcst = g_capcst ? 2 * g_capcst : 256;
    g_cst = realloc(g_cst, sizeof(CTM) * g_capcst);
  }
  CTM *z = &g_cst[g_ncst];
  ctm_init(z);
  c_cst(z, re, im);
  return g_ncst++;
}

static const char *g_p;
static int tok(char *buf, int cap) {
  while (*g_p == ' ' || *g_p == '\n' || *g_p == '\t' || *g_p == '\r') g_p++;
  if (!*g_p) return 0;
  int n = 0;
  while (*g_p && *g_p != ' ' && *g_p != '\n' && *g_p != '\t' && *g_p != '\r') {
    if (n < cap - 1) buf[n++] = *g_p;
    g_p++;
  }
  buf[n] = 0;
  return 1;
}
static long tokl(void) { char b[64]; if (!tok(b, 64)) { fprintf(stderr, "tw_v1: spec ends early\n"); abort(); } return strtol(b, NULL, 10); }

static int g_ntmp;
static Ins *g_ins; static int g_nins, g_capins;
static int *g_rd; static int g_nrd, g_caprd;
static int emit(int op, int a, int b) {
  if (g_nins == g_capins) { g_capins = g_capins ? 2 * g_capins : 64; g_ins = realloc(g_ins, sizeof(Ins) * g_capins); }
  int d = g_ntmp++;
  g_ins[g_nins].op = op; g_ins[g_nins].dst = d; g_ins[g_nins].a = a; g_ins[g_nins].b = b; g_nins++;
  return MKREF(REF_TMP, d);
}
static void addread(int s) {
  for (int i = 0; i < g_nrd; i++) if (g_rd[i] == s) return;
  if (g_nrd == g_caprd) { g_caprd = g_caprd ? 2 * g_caprd : 32; g_rd = realloc(g_rd, sizeof(int) * g_caprd); }
  g_rd[g_nrd++] = s;
}
static int parse_tree(void) {
  static char b[4096];
  if (!tok(b, sizeof b)) { fprintf(stderr, "tw_v1: tree ends early\n"); abort(); }
  mpz_t x, y; int r;
  switch (b[0]) {
    case 'v': { int s = (int)strtol(b + 1, NULL, 10); addread(s); return MKREF(REF_SLOT, s); }
    case 'c': mpz_init_set_str(x, b + 1, 10); mpz_mul_2exp(x, x, SCB); mpz_init(y); r = add_cst(x, y); mpz_clear(x); mpz_clear(y); return MKREF(REF_CST, r);
    case 'k': { char *cm = strchr(b + 1, ','); *cm = 0; mpz_init_set_str(x, b + 1, 10); mpz_init_set_str(y, cm + 1, 10);
                r = add_cst(x, y); mpz_clear(x); mpz_clear(y); return MKREF(REF_CST, r); }
    case 'i': mpz_init(x); mpz_init_set(y, SCZ); r = add_cst(x, y); mpz_clear(x); mpz_clear(y); return MKREF(REF_CST, r);
    case 'n': { int a = parse_tree(); return emit(OP_NEG, a, 0); }
    case 'j': { int a = parse_tree(); return emit(OP_CONJ, a, 0); }
    case 'a': { int a = parse_tree(); int c = parse_tree(); return emit(OP_ADD, a, c); }
    case 's': { int a = parse_tree(); int c = parse_tree(); return emit(OP_SUB, a, c); }
    case 'm': { int a = parse_tree(); int c = parse_tree(); return emit(OP_MUL, a, c); }
  }
  fprintf(stderr, "tw_v1: bad tree token %s\n", b); abort();
}

static int *g_tmpvid = NULL; static int g_captv = 0;
static int *g_vlast = NULL; static int g_capvl = 0;
static unsigned vn_hash(int op, int a, int b) {
  unsigned h = (unsigned)op * 0x9E3779B1u;
  h ^= (unsigned)a * 0x85EBCA77u; h = (h << 13) | (h >> 19);
  h ^= (unsigned)b * 0xC2B2AE3Du; h ^= h >> 16; h *= 0x7FEB352Du; h ^= h >> 15;
  return h;
}
static int vn_lookup(Prog *P, int op, int a, int b) {
  if (2 * (P->nvid + 1) >= P->hcap) {
    int ncap = P->hcap ? 2 * P->hcap : 1024;
    int *nk = malloc(sizeof(int) * ncap);
    for (int i = 0; i < ncap; i++) nk[i] = -1;
    for (int v = 0; v < P->nvid; v++) {
      unsigned h = vn_hash(P->vi[v].op, P->vi[v].a, P->vi[v].b) & (unsigned)(ncap - 1);
      while (nk[h] >= 0) h = (h + 1) & (unsigned)(ncap - 1);
      nk[h] = v;
    }
    free(P->hkey); P->hkey = nk; P->hcap = ncap;
  }
  unsigned h = vn_hash(op, a, b) & (unsigned)(P->hcap - 1);
  while (P->hkey[h] >= 0) {
    VI *x = &P->vi[P->hkey[h]];
    if (x->op == op && x->a == a && x->b == b) return P->hkey[h];
    h = (h + 1) & (unsigned)(P->hcap - 1);
  }
  if (P->nvid == P->capvid) { P->capvid = P->capvid ? 2 * P->capvid : 1024; P->vi = realloc(P->vi, sizeof(VI) * P->capvid); }
  int v = P->nvid++;
  P->vi[v].op = op; P->vi[v].a = a; P->vi[v].b = b;
  P->hkey[h] = v;
  return v;
}
static void vn_step(Prog *P, Step *S, int si) {
  if (g_captv < S->ntmp + 1) { g_captv = S->ntmp + 64; g_tmpvid = realloc(g_tmpvid, sizeof(int) * g_captv); }
  int *list = malloc(sizeof(int) * (S->nins ? S->nins : 1));
  int nl = 0;
  S->resref = -1;
  for (int q = 0; q < S->nins; q++) {
    Ins *I = &S->ins[q];
    int binary = (I->op == OP_ADD || I->op == OP_SUB || I->op == OP_MUL);
    int a = I->a, b = binary ? I->b : 0;
    if (REFTY(a) == REF_TMP) a = MKREF(REF_VID, g_tmpvid[REFIX(a)]);
    if (binary && REFTY(b) == REF_TMP) b = MKREF(REF_VID, g_tmpvid[REFIX(b)]);
    if (I->op == OP_COPY) {
      if (q != S->nins - 1) { fprintf(stderr, "tw_v4: OP_COPY not at the root\n"); abort(); }
      S->resref = a;
      continue;
    }
    if ((I->op == OP_ADD || I->op == OP_MUL) && a > b) { int t = a; a = b; b = t; }
    int v = vn_lookup(P, I->op, a, b);
    g_tmpvid[I->dst] = v;
    if (g_capvl <= v) {
      int nc = v + 1024;
      g_vlast = realloc(g_vlast, sizeof(int) * nc);
      for (int z = g_capvl; z < nc; z++) g_vlast[z] = -1;
      g_capvl = nc;
    }
    if (g_vlast[v] != si) { g_vlast[v] = si; list[nl++] = v; }
  }
  if (S->resref < 0) S->resref = MKREF(REF_VID, g_tmpvid[S->res]);
  S->nv = nl; S->vids = list;
}

static void parse_prog(Prog *P) {
  P->n = (int)tokl();
  P->st = calloc(P->n, sizeof(Step));
  P->maxslot = 0; P->maxtmp = 1;
  P->nvid = 0; P->capvid = 0; P->vi = NULL; P->hkey = NULL; P->hcap = 0;
  P->slot2step = malloc(sizeof(int) * 4096); for (int z = 0; z < 4096; z++) P->slot2step[z] = -1;
  P->dupslot = 0; P->minwrite = 1 << 30;
  for (int z = 0; z < g_capvl; z++) g_vlast[z] = -1;
  char b[16];
  for (int i = 0; i < P->n; i++) {
    Step *S = &P->st[i];
    tok(b, sizeof b);
    S->slot = (int)tokl();
    if (S->slot < 0 || S->slot >= 4096) { fprintf(stderr, "tw_v5: slot %d out of range\n", S->slot); abort(); }
    if (P->slot2step[S->slot] >= 0) P->dupslot = 1;
    P->slot2step[S->slot] = i;
    if (S->slot < P->minwrite) P->minwrite = S->slot;
    if (S->slot > P->maxslot) P->maxslot = S->slot;
    if (b[0] == 'C') {
      S->kind = K_CE;
      g_ntmp = 0; g_nins = 0; g_nrd = 0;
      int r = parse_tree();
      if (REFTY(r) != REF_TMP) r = emit(OP_COPY, r, 0);
      S->res = REFIX(r);
      S->nins = g_nins; S->ntmp = g_ntmp;
      S->ins = malloc(sizeof(Ins) * (g_nins ? g_nins : 1)); memcpy(S->ins, g_ins, sizeof(Ins) * g_nins);
      S->nreads = g_nrd;
      S->reads = malloc(sizeof(int) * (g_nrd ? g_nrd : 1)); memcpy(S->reads, g_rd, sizeof(int) * g_nrd);
      for (int q = 0; q < g_nrd; q++) if (g_rd[q] > P->maxslot) P->maxslot = g_rd[q];
      if (g_ntmp > P->maxtmp) P->maxtmp = g_ntmp;
      vn_step(P, S, i);
    } else {
      S->kind = b[0] == 'R' ? K_RCP : K_SQRT;
      if (b[0] != 'R' && b[0] != 'S') { fprintf(stderr, "tw_v1: bad step kind %s\n", b); abort(); }
      S->arg = (int)tokl();
      if (S->arg > P->maxslot) P->maxslot = S->arg;
    }
  }
}

static void parse_fset(FSet *F) {
  F->n = (int)tokl();
  F->f = calloc(F->n, sizeof(Form));
  for (int c = 0; c < F->n; c++) {
    Form *f = &F->f[c];
    f->ncl = (int)tokl();
    f->len = calloc(f->ncl ? f->ncl : 1, sizeof(int));
    f->at = calloc(f->ncl ? f->ncl : 1, sizeof(int *));
    for (int q = 0; q < f->ncl; q++) {
      f->len[q] = (int)tokl();
      f->at[q] = malloc(sizeof(int) * (f->len[q] ? f->len[q] : 1));
      for (int a = 0; a < f->len[q]; a++) {
        f->at[q][a] = (int)tokl();
        if (f->at[q][a] < 0 || f->at[q][a] / 4 >= 4096) { fprintf(stderr, "tw_v1: atom %d out of range\n", f->at[q][a]); abort(); }
      }
    }
  }
}

#define NSLOT 4096
static CTM *g_own;
static CTM **g_env;
static CTM *g_tmp;
static int g_maxtmp = 0;
static CTM ZC, C9, C10, C8, C12;
static int g_poison;

static CTM *refp(int r) {
  switch (REFTY(r)) {
    case REF_SLOT: return g_env[REFIX(r)];
    case REF_TMP: return &g_tmp[REFIX(r)];
    default: return &g_cst[REFIX(r)];
  }
}

static void run_steps(Prog *P, int from, int to, const Ctx *X) {
  for (int i = from; i < to; i++) {
    Step *S = &P->st[i];
    int s = S->slot;
    if (S->kind == K_CE) {
      int bad = 0;
      for (int q = 0; q < S->nreads; q++) if (!g_env[S->reads[q]]) { bad = 1; break; }
      if (bad) { g_env[s] = NULL; g_poison++; continue; }
      for (int q = 0; q < S->nins; q++) {
        Ins *I = &S->ins[q];
        CTM *d = &g_tmp[I->dst];
        CTM *a = refp(I->a);
        switch (I->op) {
          case OP_ADD: c_add(d, a, refp(I->b), X); break;
          case OP_SUB: c_sub(d, a, refp(I->b), X); break;
          case OP_MUL: c_mul(d, a, refp(I->b), X); break;
          case OP_NEG: c_neg(d, a, X); break;
          case OP_CONJ: c_conj(d, a, X); break;
          case OP_COPY: c_copy(d, a, X); break;
        }
      }

      CTM *res = &g_tmp[S->res];
      CTM t = g_own[s]; g_own[s] = *res; *res = t;
      g_own[s].re.ep = 0; g_own[s].im.ep = 0;
      res->re.ep = 0; res->im.ep = 0;
      g_env[s] = &g_own[s];
    } else {
      CTM *a = g_env[S->arg];
      if (!a) { g_env[s] = NULL; g_poison++; continue; }
      int ok;
      CTM *d = &g_tmp[0];
      if (S->kind == K_RCP) ok = c_recip(d, a, X); else ok = c_sqrt(d, a, X);
      if (!ok) { g_env[s] = NULL; g_poison++; continue; }
      CTM t = g_own[s]; g_own[s] = *d; *d = t;
      g_own[s].re.ep = 0; g_own[s].im.ep = 0;
      d->re.ep = 0; d->im.ep = 0;
      g_env[s] = &g_own[s];
    }
  }
}

static int atom_ok(int a, const Ctx *X) {
  CTM *z = g_env[a / 4];
  if (!z) return 0;
  switch (a % 4) {
    case 0: return tposB(&z->re, X);
    case 1: return tnegB(&z->re, X);
    case 2: return tposB(&z->im, X);
    default: return tnegB(&z->im, X);
  }
}
static int form_ok(Form *f, const Ctx *X) {
  for (int q = 0; q < f->ncl; q++) {
    int all = 1;
    for (int a = 0; a < f->len[q]; a++) if (!atom_ok(f->at[q][a], X)) { all = 0; break; }
    if (all) return 1;
  }
  return 0;
}

typedef __int128 i128;
typedef unsigned __int128 u128;
static Ctx XC;
#define FB 124
#define FLIM (((i128)1) << FB)
#define FITS(x) ((x) < FLIM && (x) > -FLIM)

typedef struct TMF { i128 c, e, l[KMAX], Q[PMAX], la, qa; unsigned long ep; } TMF;
typedef struct CTMF { TMF re, im; } CTMF;
typedef struct CtxF { int k, np; const int *pl; i128 h[KMAX]; uint64_t hh[PMAX][3]; i128 eadd; unsigned long ep; int ok; } CtxF;

typedef struct { uint64_t w[4]; } A256;
static inline void a_zero(A256 *a) { a->w[0] = a->w[1] = a->w[2] = a->w[3] = 0; }
static inline void a_addmag(A256 *a, uint64_t r0, uint64_t r1, uint64_t r2, uint64_t r3, int neg) {
  if (neg) {
    r0 = ~r0; r1 = ~r1; r2 = ~r2; r3 = ~r3;
    r0 += 1;
    uint64_t c = (r0 == 0);
    r1 += c; c = c && (r1 == 0);
    r2 += c; c = c && (r2 == 0);
    r3 += c;
  }
  u128 t = (u128)a->w[0] + r0; a->w[0] = (uint64_t)t;
  t = (t >> 64) + a->w[1] + r1; a->w[1] = (uint64_t)t;
  t = (t >> 64) + a->w[2] + r2; a->w[2] = (uint64_t)t;
  a->w[3] = (uint64_t)((t >> 64) + a->w[3] + r3);
}
static inline void a_addprod(A256 *a, i128 x, i128 y) {
  if (x == 0 || y == 0) return;
  int neg = (x < 0) != (y < 0);
  u128 ux = x < 0 ? -(u128)x : (u128)x, uy = y < 0 ? -(u128)y : (u128)y;
  uint64_t x0 = (uint64_t)ux, x1 = (uint64_t)(ux >> 64), y0 = (uint64_t)uy, y1 = (uint64_t)(uy >> 64);
  u128 p00 = (u128)x0 * y0, p01 = (u128)x0 * y1, p10 = (u128)x1 * y0, p11 = (u128)x1 * y1;
  uint64_t r0 = (uint64_t)p00;
  u128 t = (p00 >> 64) + (uint64_t)p01 + (uint64_t)p10;
  uint64_t r1 = (uint64_t)t;
  t = (t >> 64) + (p01 >> 64) + (p10 >> 64) + (uint64_t)p11;
  uint64_t r2 = (uint64_t)t;
  uint64_t r3 = (uint64_t)((t >> 64) + (p11 >> 64));
  a_addmag(a, r0, r1, r2, r3, neg);
}
static inline void a_addi(A256 *a, i128 x) {
  if (x == 0) return;
  u128 u = x < 0 ? -(u128)x : (u128)x;
  a_addmag(a, (uint64_t)u, (uint64_t)(u >> 64), 0, 0, x < 0);
}
static inline int a_shr80(const A256 *a, i128 *out) {
  uint64_t w1 = a->w[1], w2 = a->w[2], w3 = a->w[3];
  uint64_t r0 = (w1 >> 16) | (w2 << 48);
  uint64_t r1 = (w2 >> 16) | (w3 << 48);
  int64_t r2 = (int64_t)w3 >> 16;
  if (r2 != ((int64_t)r1 >> 63)) return 1;
  i128 v = (i128)(((u128)r1 << 64) | r0);
  if (!FITS(v)) return 1;
  *out = v;
  return 0;
}
static inline int a_cshr80(A256 *a, i128 *out) {
  a_addmag(a, ~(uint64_t)0, 0xFFFFULL, 0, 0, 0);
  return a_shr80(a, out);
}

typedef struct { uint64_t w[6]; } U384;
static inline void u_addprod(U384 *a, u128 x, const uint64_t hh[3]) {
  uint64_t x0 = (uint64_t)x, x1 = (uint64_t)(x >> 64);
  u128 m00 = (u128)x0 * hh[0], m01 = (u128)x0 * hh[1], m02 = (u128)x0 * hh[2];
  u128 m10 = (u128)x1 * hh[0], m11 = (u128)x1 * hh[1], m12 = (u128)x1 * hh[2];
  uint64_t p[5];
  p[0] = (uint64_t)m00;
  u128 t = (m00 >> 64) + (uint64_t)m01 + (uint64_t)m10; p[1] = (uint64_t)t;
  t = (t >> 64) + (m01 >> 64) + (m10 >> 64) + (uint64_t)m02 + (uint64_t)m11; p[2] = (uint64_t)t;
  t = (t >> 64) + (m02 >> 64) + (m11 >> 64) + (uint64_t)m12; p[3] = (uint64_t)t;
  t = (t >> 64) + (m12 >> 64); p[4] = (uint64_t)t;
  u128 cy = 0;
  for (int i = 0; i < 5; i++) { cy += (u128)a->w[i] + p[i]; a->w[i] = (uint64_t)cy; cy >>= 64; }
  a->w[5] += (uint64_t)cy;
}
static inline int u_cshr160(U384 *a, i128 *out) {
  uint64_t add[3] = {~(uint64_t)0, ~(uint64_t)0, 0xFFFFFFFFULL};
  u128 cy = 0;
  for (int i = 0; i < 6; i++) { cy += (u128)a->w[i] + (i < 3 ? add[i] : 0); a->w[i] = (uint64_t)cy; cy >>= 64; }
  uint64_t r0 = (a->w[2] >> 32) | (a->w[3] << 32);
  uint64_t r1 = (a->w[3] >> 32) | (a->w[4] << 32);
  uint64_t r2 = (a->w[4] >> 32) | (a->w[5] << 32);
  if (r2 || (a->w[5] >> 32) || (r1 >> (FB - 64))) return 1;
  *out = (i128)(((u128)r1 << 64) | r0);
  return 0;
}

static int z2i(i128 *out, const mpz_t z) {
  if (mpz_sizeinbase(z, 2) > FB) return 1;
  size_t n = mpz_size(z);
  u128 u = 0;
  if (n > 0) u = (u128)mpz_getlimbn(z, 0);
  if (n > 1) u |= (u128)mpz_getlimbn(z, 1) << 64;
  *out = mpz_sgn(z) < 0 ? -(i128)u : (i128)u;
  return 0;
}
static void i2z(mpz_t z, i128 v) {
  int neg = v < 0;
  u128 u = neg ? -(u128)v : (u128)v;
  mpz_set_ui(z, (unsigned long)(u >> 64));
  mpz_mul_2exp(z, z, 64);
  mpz_add_ui(z, z, (unsigned long)u);
  if (neg) mpz_neg(z, z);
}
static int tm2f(TMF *f, const TM *a) {
  if (z2i(&f->c, a->c) || z2i(&f->e, a->e)) return 1;
  for (int t = 0; t < KMAX; t++) if (z2i(&f->l[t], a->l[t])) return 1;
  for (int p = 0; p < PMAX; p++) if (z2i(&f->Q[p], a->Q[p])) return 1;
  f->la = 0; f->qa = 0;
  f->ep = a->ep == EPC ? EPC : 0;
  return 0;
}
static int tm2f_k(TMF *f, const TM *a, const Ctx *X) {
  if (z2i(&f->c, a->c) || z2i(&f->e, a->e)) return 1;
  for (int t = 0; t < X->k; t++) if (z2i(&f->l[t], a->l[t])) return 1;
  for (int i = 0; i < X->np; i++) if (z2i(&f->Q[X->pl[i]], a->Q[X->pl[i]])) return 1;
  f->la = 0; f->qa = 0; f->ep = 0;
  return 0;
}
static void f2tm_k(TM *a, const TMF *f, int k, int np, const int *pl) {
  i2z(a->c, f->c); i2z(a->e, f->e);
  for (int t = 0; t < k; t++) i2z(a->l[t], f->l[t]);
  for (int i = 0; i < np; i++) i2z(a->Q[pl[i]], f->Q[pl[i]]);
  a->ep = 0;
}

static unsigned long g_epochf = 1u << 20;
static int ctxf_set(CtxF *X, int k, mpz_t *h) {
  static const int PL4[10] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9};
  X->k = k;
  X->np = k == 4 ? 10 : (k == 3 ? 6 : 3);
  X->pl = k == 4 ? PL4 : (k == 3 ? PL3 : PL2);
  X->ok = 0;
  X->ep = ++g_epochf;
  for (int t = 0; t < k; t++) {
    if (mpz_sgn(h[t]) < 0 || mpz_sizeinbase(h[t], 2) > 96) return 1;
    if (z2i(&X->h[t], h[t])) return 1;
  }
  for (int i = 0; i < X->np; i++) {
    int p = X->pl[i];
    mpz_mul(T1, h[PS[p]], h[PT[p]]);
    for (int j = 0; j < 3; j++) X->hh[p][j] = (uint64_t)mpz_getlimbn(T1, j);
    if (mpz_size(T1) > 3) return 1;
  }
  if (z2i(&X->eadd, XC.eadd)) return 1;
  X->ok = 1;
  return 0;
}

static int g_ovf;
#define OVF(cond) do { if (cond) { g_ovf = 1; return; } } while (0)

static inline void tf_mag(TMF *a, const CtxF *X) {
  if (a->ep == EPC || a->ep == X->ep) return;
  A256 s; a_zero(&s);
  for (int t = 0; t < X->k; t++) if (a->l[t]) a_addprod(&s, a->l[t] < 0 ? -a->l[t] : a->l[t], X->h[t]);
  OVF(a_cshr80(&s, &a->la));
  U384 q; memset(&q, 0, sizeof q);
  for (int i = 0; i < X->np; i++) {
    int p = X->pl[i];
    if (a->Q[p]) u_addprod(&q, a->Q[p] < 0 ? -(u128)a->Q[p] : (u128)a->Q[p], X->hh[p]);
  }
  OVF(u_cshr160(&q, &a->qa));
  a->ep = X->ep;
}
static inline void tf_add(TMF *r, const TMF *a, const TMF *b, const CtxF *X) {
  r->c = a->c + b->c; OVF(!FITS(r->c));
  for (int t = 0; t < X->k; t++) { r->l[t] = a->l[t] + b->l[t]; OVF(!FITS(r->l[t])); }
  for (int i = 0; i < X->np; i++) { int p = X->pl[i]; r->Q[p] = a->Q[p] + b->Q[p]; OVF(!FITS(r->Q[p])); }
  r->e = a->e + b->e; OVF(!FITS(r->e));
  r->ep = 0;
}
static inline void tf_sub(TMF *r, const TMF *a, const TMF *b, const CtxF *X) {
  r->c = a->c - b->c; OVF(!FITS(r->c));
  for (int t = 0; t < X->k; t++) { r->l[t] = a->l[t] - b->l[t]; OVF(!FITS(r->l[t])); }
  for (int i = 0; i < X->np; i++) { int p = X->pl[i]; r->Q[p] = a->Q[p] - b->Q[p]; OVF(!FITS(r->Q[p])); }
  r->e = a->e + b->e; OVF(!FITS(r->e));
  r->ep = 0;
}
static inline void tf_neg(TMF *r, const TMF *a, const CtxF *X) {
  r->c = -a->c;
  for (int t = 0; t < X->k; t++) r->l[t] = -a->l[t];
  for (int i = 0; i < X->np; i++) { int p = X->pl[i]; r->Q[p] = -a->Q[p]; }
  r->e = a->e;
  r->ep = 0;
}
static inline void tf_copy(TMF *r, const TMF *a, const CtxF *X) {
  r->c = a->c; r->e = a->e;
  for (int t = 0; t < X->k; t++) r->l[t] = a->l[t];
  for (int i = 0; i < X->np; i++) { int p = X->pl[i]; r->Q[p] = a->Q[p]; }
  r->ep = 0;
}
static inline void tf_mul(TMF *r, TMF *a, TMF *b, const CtxF *X) {
  tf_mag(a, X); if (g_ovf) return;
  tf_mag(b, X); if (g_ovf) return;
  A256 s;
  a_zero(&s); a_addprod(&s, a->c, b->c); OVF(a_shr80(&s, &r->c));
  for (int t = 0; t < X->k; t++) {
    a_zero(&s); a_addprod(&s, a->c, b->l[t]); a_addprod(&s, b->c, a->l[t]);
    OVF(a_shr80(&s, &r->l[t]));
  }
  for (int i = 0; i < X->np; i++) {
    int p = X->pl[i], ss = PS[p], tt = PT[p];
    a_zero(&s);
    a_addprod(&s, a->c, b->Q[p]); a_addprod(&s, b->c, a->Q[p]);
    a_addprod(&s, a->l[ss], b->l[tt]);
    if (ss != tt) a_addprod(&s, a->l[tt], b->l[ss]);
    OVF(a_shr80(&s, &r->Q[p]));
  }
  a_zero(&s);
  a_addprod(&s, a->c < 0 ? -a->c : a->c, b->e);
  a_addprod(&s, b->c < 0 ? -b->c : b->c, a->e);
  a_addprod(&s, a->la + a->qa + a->e, b->la + b->qa + b->e);
  a_addprod(&s, -a->la, b->la);
  OVF(a_cshr80(&s, &r->e));
  r->e += X->eadd; OVF(!FITS(r->e));
  r->ep = 0;
}

static CTMF MF1, MF2;
static inline void cf_mul(CTMF *r, CTMF *z, CTMF *w, const CtxF *X) {
  tf_mul(&MF1.re, &z->re, &w->re, X); if (g_ovf) return;
  tf_mul(&MF1.im, &z->im, &w->im, X); if (g_ovf) return;
  tf_mul(&MF2.re, &z->re, &w->im, X); if (g_ovf) return;
  tf_mul(&MF2.im, &z->im, &w->re, X); if (g_ovf) return;
  tf_sub(&r->re, &MF1.re, &MF1.im, X); if (g_ovf) return;
  tf_add(&r->im, &MF2.re, &MF2.im, X);
}

typedef struct H { CTMF *f; CTM *b; } H;
static H *g_envh, *g_tmph, *g_csth;
static CTMF *g_ownf, *g_tmpf, *g_cstf;
static int g_ncstf = 0, g_maxtmpf = 0, g_maxslot = NSLOT - 1;
static CTMF ZCF, C8F, C9F, C10F, C12F, g_litsf[64], g_midsf[1024];
static int g_litfit[64], g_midfit[1024];
static H g_c8h, g_c9h, g_c10h, g_c12h;
static CTM CVA, CVB;
static long g_nfop[4], g_nbop[4];
static int g_bitsdiag = 0;
static long g_bitsh[32], g_bitsa[32];
static long g_stepgmp[4][2048];
static long g_stepbig[4][2048];
static int g_curprog = 0;
static long g_st_hyb[8], g_st_gmp[8];
static int g_last_fast = 0, g_last_k = 0;
static const H HNONE = {NULL, NULL};

static void f2c_k(CTM *z, const CTMF *f, const CtxF *X) {
  f2tm_k(&z->re, &f->re, X->k, X->np, X->pl);
  f2tm_k(&z->im, &f->im, X->k, X->np, X->pl);
}
static int c2f_k(CTMF *f, const CTM *z, const Ctx *X) { return tm2f_k(&f->re, &z->re, X) || tm2f_k(&f->im, &z->im, X); }
static int c2f_all(CTMF *f, const CTM *z) { return tm2f(&f->re, &z->re) || tm2f(&f->im, &z->im); }

static void hop(int op, H *d, CTMF *df, CTM *db, H a, H b, const CtxF *XF) {
  int unary = (op == OP_NEG || op == OP_CONJ || op == OP_COPY);
  if (a.f && (unary || b.f)) {
    g_ovf = 0;
    switch (op) {
      case OP_ADD: tf_add(&df->re, &a.f->re, &b.f->re, XF); if (!g_ovf) tf_add(&df->im, &a.f->im, &b.f->im, XF); break;
      case OP_SUB: tf_sub(&df->re, &a.f->re, &b.f->re, XF); if (!g_ovf) tf_sub(&df->im, &a.f->im, &b.f->im, XF); break;
      case OP_MUL: cf_mul(df, a.f, b.f, XF); break;
      case OP_NEG: tf_neg(&df->re, &a.f->re, XF); tf_neg(&df->im, &a.f->im, XF); break;
      case OP_CONJ: tf_copy(&df->re, &a.f->re, XF); tf_neg(&df->im, &a.f->im, XF); break;
      default: tf_copy(&df->re, &a.f->re, XF); tf_copy(&df->im, &a.f->im, XF); break;
    }
    if (!g_ovf) { d->f = df; d->b = NULL; g_nfop[g_curprog]++; return; }
  }
  CTM *A = a.b;
  if (!A) { f2c_k(&CVA, a.f, XF); A = &CVA; }
  CTM *B = NULL;
  if (!unary) { B = b.b; if (!B) { f2c_k(&CVB, b.f, XF); B = &CVB; } }
  switch (op) {
    case OP_ADD: c_add(db, A, B, &XC); break;
    case OP_SUB: c_sub(db, A, B, &XC); break;
    case OP_MUL: c_mul(db, A, B, &XC); break;
    case OP_NEG: c_neg(db, A, &XC); break;
    case OP_CONJ: c_conj(db, A, &XC); break;
    default: c_copy(db, A, &XC); break;
  }
  g_nbop[g_curprog]++;
  if (!c2f_k(df, db, &XC)) { d->f = df; d->b = NULL; } else { d->f = NULL; d->b = db; }
  if (g_bitsdiag) {
    size_t mb = 0, ma = 0;
    TM *ts[2] = {&db->re, &db->im};
    for (int u = 0; u < 2; u++) {
      size_t x = mpz_sizeinbase(ts[u]->c, 2); if (x > mb) mb = x;
      x = mpz_sizeinbase(ts[u]->e, 2); if (x > mb) mb = x;
      for (int t = 0; t < XC.k; t++) { x = mpz_sizeinbase(ts[u]->l[t], 2); if (x > mb) mb = x; }
      for (int i = 0; i < XC.np; i++) { x = mpz_sizeinbase(ts[u]->Q[XC.pl[i]], 2); if (x > mb) mb = x; }
    }
    TM *as[2] = {&A->re, &A->im};
    for (int u = 0; u < 2; u++) {
      size_t x = mpz_sizeinbase(as[u]->c, 2); if (x > ma) ma = x;
      x = mpz_sizeinbase(as[u]->e, 2); if (x > ma) ma = x;
      for (int t = 0; t < XC.k; t++) { x = mpz_sizeinbase(as[u]->l[t], 2); if (x > ma) ma = x; }
      for (int i = 0; i < XC.np; i++) { x = mpz_sizeinbase(as[u]->Q[XC.pl[i]], 2); if (x > ma) ma = x; }
    }
    g_bitsh[mb / 16 < 31 ? mb / 16 : 31]++;
    g_bitsa[ma / 16 < 31 ? ma / 16 : 31]++;
  }
}

static H *g_vh = NULL;
static CTMF *g_vf = NULL;
static CTM *g_vb = NULL;
static unsigned long *g_vstamp = NULL;
static int g_maxvid = 0;
static unsigned long g_evid = 1;

static inline H refh(int r) {
  switch (REFTY(r)) {
    case REF_SLOT: return g_envh[REFIX(r)];
    case REF_TMP: return g_tmph[REFIX(r)];
    case REF_VID: return g_vh[REFIX(r)];
    default: return g_csth[REFIX(r)];
  }
}

static void run_steps_h(Prog *P, int from, int to, const CtxF *XF) {
  for (int i = from; i < to; i++) {
    Step *S = &P->st[i];
    int s = S->slot;
    if (S->kind == K_CE) {
      int bad = 0;
      for (int q = 0; q < S->nreads; q++) { H v = g_envh[S->reads[q]]; if (!v.f && !v.b) { bad = 1; break; } }
      if (bad) { g_envh[s] = HNONE; g_poison++; continue; }
      long nb0 = g_nbop[g_curprog];
      for (int q = 0; q < S->nv; q++) {
        int v = S->vids[q];
        if (g_vstamp[v] == g_evid) continue;
        VI *I = &P->vi[v];
        int unary = (I->op == OP_NEG || I->op == OP_CONJ);
        hop(I->op, &g_vh[v], &g_vf[v], &g_vb[v], refh(I->a), unary ? HNONE : refh(I->b), XF);
        g_vstamp[v] = g_evid;
      }
      g_envh[s] = refh(S->resref);
      if (g_bitsdiag && i < 2048) { g_stepgmp[g_curprog][i] += g_nbop[g_curprog] - nb0; if (g_envh[s].b) g_stepbig[g_curprog][i]++; }
    } else {
      H a = g_envh[S->arg];
      if (!a.f && !a.b) { g_envh[s] = HNONE; g_poison++; continue; }
      CTM *A = a.b;
      if (!A) { f2c_k(&CVA, a.f, XF); A = &CVA; }
      CTM *r = &g_tmp[0];
      int ok = S->kind == K_RCP ? c_recip(r, A, &XC) : c_sqrt(r, A, &XC);
      g_nbop[g_curprog]++;
      if (!ok) { g_envh[s] = HNONE; g_poison++; continue; }
      CTM t = g_own[s]; g_own[s] = *r; *r = t;
      if (!c2f_k(&g_ownf[s], &g_own[s], &XC)) { g_envh[s].f = &g_ownf[s]; g_envh[s].b = NULL; }
      else { g_envh[s].f = NULL; g_envh[s].b = &g_own[s]; }
    }
  }
}

static inline int tposBf(TMF *a, const CtxF *X) { tf_mag(a, X); return a->la + a->qa + a->e < a->c; }
static inline int tnegBf(TMF *a, const CtxF *X) { tf_mag(a, X); return a->c + a->la + a->qa + a->e < 0; }
static int atom_okh(int a, const CtxF *XF) {
  H z = g_envh[a / 4];
  if (!z.f && !z.b) return 0;
  int j = a % 4, pos = (j % 2 == 0);
  if (z.f) {
    TMF *t = j < 2 ? &z.f->re : &z.f->im;
    g_ovf = 0;
    int r = pos ? tposBf(t, XF) : tnegBf(t, XF);
    if (!g_ovf) return r;
    f2tm_k(&CVA.re, t, XF->k, XF->np, XF->pl);
    return pos ? tposB(&CVA.re, &XC) : tnegB(&CVA.re, &XC);
  }
  TM *t = j < 2 ? &z.b->re : &z.b->im;
  return pos ? tposB(t, &XC) : tnegB(t, &XC);
}
static int form_okh(Form *f, const CtxF *X) {
  for (int q = 0; q < f->ncl; q++) {
    int all = 1;
    for (int a = 0; a < f->len[q]; a++) if (!atom_okh(f->at[q][a], X)) { all = 0; break; }
    if (all) return 1;
  }
  return 0;
}

static int g_lazy = 1;
static int g_lazy_ok = 1;
static unsigned long *g_sstamp = NULL;
static H demand(Prog *P, int s, int upto, const CtxF *XF) {
  int i = P->slot2step[s];
  if (i < 0) return g_envh[s];
  if (i >= upto) return HNONE;
  if (g_sstamp[s] == g_evid) return g_envh[s];
  Step *S = &P->st[i];
  H r = HNONE;
  if (S->kind == K_CE) {
    int bad = 0;
    for (int q = 0; q < S->nreads; q++) { H v = demand(P, S->reads[q], i, XF); if (!v.f && !v.b) { bad = 1; break; } }
    if (!bad) {
      for (int q = 0; q < S->nv; q++) {
        int v = S->vids[q];
        if (g_vstamp[v] == g_evid) continue;
        VI *I = &P->vi[v];
        int unary = (I->op == OP_NEG || I->op == OP_CONJ);
        hop(I->op, &g_vh[v], &g_vf[v], &g_vb[v], refh(I->a), unary ? HNONE : refh(I->b), XF);
        g_vstamp[v] = g_evid;
      }
      r = refh(S->resref);
    }
  } else {
    H a = demand(P, S->arg, i, XF);
    if (a.f || a.b) {
      CTM *A = a.b;
      if (!A) { f2c_k(&CVA, a.f, XF); A = &CVA; }
      CTM *rr = &g_tmp[0];
      int ok = S->kind == K_RCP ? c_recip(rr, A, &XC) : c_sqrt(rr, A, &XC);
      g_nbop[g_curprog]++;
      if (ok) {
        CTM t = g_own[s]; g_own[s] = *rr; *rr = t;
        if (!c2f_k(&g_ownf[s], &g_own[s], &XC)) { r.f = &g_ownf[s]; r.b = NULL; }
        else { r.f = NULL; r.b = &g_own[s]; }
      }
    }
  }
  g_envh[s] = r;
  g_sstamp[s] = g_evid;
  return r;
}
static int atom_okd(Prog *P, int a, int upto, const CtxF *XF) {
  H z = demand(P, a / 4, upto, XF);
  if (!z.f && !z.b) return 0;
  return atom_okh(a, XF);
}
static int form_okd(Prog *P, Form *f, int upto, const CtxF *X) {
  for (int q = 0; q < f->ncl; q++) {
    int all = 1;
    for (int a = 0; a < f->len[q]; a++) if (!atom_okd(P, f->at[q][a], upto, X)) { all = 0; break; }
    if (all) return 1;
  }
  return 0;
}

static void demand_all(Prog *P, int upto, const CtxF *XF) {
  for (int i = 0; i < upto && i < P->n; i++) (void)demand(P, P->st[i].slot, upto, XF);
}

static Prog PK1, PA, PB, PTZ;
static int g_nb1;
static FSet FK1, FT, FU, FT0, FTZ;
static int g_outs[64], g_nouts, g_mid[1024], g_nmid, g_n2, g_margin;
static int g_rdB[1024], g_nrdB, g_rdB1[1024], g_nrdB1;
static CTM g_lits[64];
static CTM g_mids[1024];
static int g_midok[1024];
static int g_have[NSLOT];
static mpz_t HALFZ, OMGNZ;
static Ctx XC;
static int g_inited = 0;

static void set_special(const mpz_t *bc, int k) {

  tm_zero(&C8.re); tm_zero(&C8.im);
  mpz_set(C8.re.c, bc[2]); mpz_set(C8.re.l[2], SCZ); C8.re.ep = 0;
  if (k == 4) {
    tm_zero(&C12.re); tm_zero(&C12.im);
    mpz_set(C12.re.c, bc[3]); mpz_set(C12.re.l[3], SCZ); C12.re.ep = 0;
  }
}

static void env_reset(int ninit, int k) {
  for (int s = 0; s < NSLOT; s++) g_env[s] = NULL;
  for (int s = 0; s < ninit; s++) g_env[s] = &ZC;
  for (int i = 0; i < g_nouts; i++) g_env[g_outs[i]] = &g_lits[i];
  g_env[8] = &C8; g_env[9] = &C9; g_env[10] = &C10;
  if (k == 4) g_env[12] = &C12;
  g_poison = 0;
}

static int parse_box(const char *txt, int k, mpz_t *bc, mpz_t *bh) {
  const char *p = txt; char buf[128];
  for (int i = 0; i < 2 * k; i++) {
    while (*p == ' ') p++;
    int n = 0;
    while (*p && *p != ' ' && n < 127) buf[n++] = *p++;
    buf[n] = 0;
    if (!n) return -1;
    mpz_set_str(i < k ? bc[i] : bh[i - k], buf, 10);
  }
  return 0;
}

static mpz_t BC[KMAX], BH[KMAX];

int tw_init(const char *spec) {
  if (!g_inited) {
    mpz_init(T1); mpz_init(T2); mpz_init(T3); mpz_init(T4); mpz_init(T5);
    mpz_init(SCZ); mpz_init(SC2Z); mpz_init(ZEROZ); mpz_init(HALFZ); mpz_init(OMGNZ);
    mpz_init(RRr); mpz_init(RRi); mpz_init(RHO); mpz_init(EX); mpz_init(SRr); mpz_init(SRi); mpz_init(S2r); mpz_init(S2i);
    mpz_ui_pow_ui(SCZ, 2, SCB); mpz_ui_pow_ui(SC2Z, 2, 2 * SCB);
    for (int t = 0; t < KMAX; t++) { mpz_init(XC.h[t]); mpz_init(BC[t]); mpz_init(BH[t]); }
    for (int p = 0; p < PMAX; p++) mpz_init(XC.hh[p]);
    mpz_init(XC.eadd);
    ctm_init(&M1); ctm_init(&M2);
    ctm_init(&R1); ctm_init(&R2); ctm_init(&R3); ctm_init(&R4); ctm_init(&R5); ctm_init(&R6);
    ctm_init(&ZC); ctm_init(&C9); ctm_init(&C10); ctm_init(&C8); ctm_init(&C12);
    tm_zero(&ZC.re); tm_zero(&ZC.im);
    g_own = malloc(sizeof(CTM) * NSLOT); for (int s = 0; s < NSLOT; s++) ctm_init(&g_own[s]);
    g_env = calloc(NSLOT, sizeof(CTM *));
    for (int i = 0; i < 64; i++) ctm_init(&g_lits[i]);
    for (int i = 0; i < 1024; i++) ctm_init(&g_mids[i]);
    g_inited = 1;
  }
  g_p = spec;
  char b[64];
  while (tok(b, sizeof b)) {
    if (!strcmp(b, "HALF")) { tok(b, sizeof b); mpz_set_str(HALFZ, b, 10); }
    else if (!strcmp(b, "OMGN")) { tok(b, sizeof b); mpz_set_str(OMGNZ, b, 10); }
    else if (!strcmp(b, "MARGIN")) g_margin = (int)tokl();
    else if (!strcmp(b, "N2")) g_n2 = (int)tokl();
    else if (!strcmp(b, "NB1")) g_nb1 = (int)tokl();
    else if (!strcmp(b, "OUTS")) { g_nouts = (int)tokl(); for (int i = 0; i < g_nouts; i++) g_outs[i] = (int)tokl(); }
    else if (!strcmp(b, "MID")) { g_nmid = (int)tokl(); for (int i = 0; i < g_nmid; i++) g_mid[i] = (int)tokl(); }
    else if (!strcmp(b, "RDB")) { g_nrdB = (int)tokl(); for (int i = 0; i < g_nrdB; i++) g_rdB[i] = (int)tokl(); }
    else if (!strcmp(b, "RDB1")) { g_nrdB1 = (int)tokl(); for (int i = 0; i < g_nrdB1; i++) g_rdB1[i] = (int)tokl(); }
    else if (!strcmp(b, "PK1")) parse_prog(&PK1);
    else if (!strcmp(b, "PA")) parse_prog(&PA);
    else if (!strcmp(b, "PB")) parse_prog(&PB);
    else if (!strcmp(b, "PTZ")) parse_prog(&PTZ);
    else if (!strcmp(b, "FK1")) parse_fset(&FK1);
    else if (!strcmp(b, "FT")) parse_fset(&FT);
    else if (!strcmp(b, "FU")) parse_fset(&FU);
    else if (!strcmp(b, "FT0")) parse_fset(&FT0);
    else if (!strcmp(b, "FTZ")) parse_fset(&FTZ);
    else { fprintf(stderr, "tw_v1: unknown spec section %s\n", b); return -1; }
  }
  Prog *ps[4] = {&PK1, &PA, &PB, &PTZ};
  for (int i = 0; i < 4; i++) {
    if (ps[i]->maxslot >= NSLOT) { fprintf(stderr, "tw_v1: slot %d >= NSLOT\n", ps[i]->maxslot); return -1; }
    if (ps[i]->maxtmp > g_maxtmp) {
      g_tmp = realloc(g_tmp, sizeof(CTM) * ps[i]->maxtmp);
      for (int t = g_maxtmp; t < ps[i]->maxtmp; t++) ctm_init(&g_tmp[t]);
      g_maxtmp = ps[i]->maxtmp;
    }
  }

  tm_zero(&C9.re); tm_zero(&C9.im); tm_zero(&C10.re); tm_zero(&C10.im);
  mpz_neg(C9.re.c, HALFZ); mpz_set_ui(C9.re.e, 1); mpz_set(C9.im.c, OMGNZ); mpz_set_ui(C9.im.e, 1);
  mpz_neg(C10.re.c, HALFZ); mpz_set_ui(C10.re.e, 1); mpz_neg(C10.im.c, OMGNZ); mpz_set_ui(C10.im.e, 1);

  if (!g_ownf) {
    g_ownf = calloc(NSLOT, sizeof(CTMF));
    g_envh = calloc(NSLOT, sizeof(H));
    ctm_init(&CVA); ctm_init(&CVB);
    memset(&ZCF, 0, sizeof ZCF); ZCF.re.ep = EPC; ZCF.im.ep = EPC;
  }

  if (!g_sstamp) g_sstamp = calloc(NSLOT, sizeof(unsigned long));
  if (PK1.n && (PK1.dupslot || PK1.minwrite < 94)) g_lazy = 0;
  if (PA.n && (PA.dupslot || PA.minwrite < 94)) g_lazy = 0;
  if (PTZ.n && (PTZ.dupslot || PTZ.minwrite < 94)) g_lazy = 0;
  if (PB.n && (PB.dupslot || PB.minwrite < g_n2)) g_lazy = 0;
  g_lazy_ok = g_lazy;

  {
    int mv = 1;
    for (int i = 0; i < 4; i++) if (ps[i]->nvid > mv) mv = ps[i]->nvid;
    if (mv > g_maxvid) {
      g_vh = realloc(g_vh, sizeof(H) * mv);
      g_vf = realloc(g_vf, sizeof(CTMF) * mv);
      g_vb = realloc(g_vb, sizeof(CTM) * mv);
      g_vstamp = realloc(g_vstamp, sizeof(unsigned long) * mv);
      for (int v = g_maxvid; v < mv; v++) { ctm_init(&g_vb[v]); memset(&g_vf[v], 0, sizeof(CTMF)); g_vh[v] = HNONE; g_vstamp[v] = 0; }
      g_maxvid = mv;
    }
  }
  g_maxslot = 0;
  for (int i = 0; i < 4; i++) if (ps[i]->maxslot > g_maxslot) g_maxslot = ps[i]->maxslot;
  if (g_maxslot < 94 + 1) g_maxslot = 94 + 1;
  if (g_n2 > g_maxslot) g_maxslot = g_n2;
  for (int i = 0; i < g_nmid; i++) if (g_mid[i] > g_maxslot) g_maxslot = g_mid[i];
  {
    FSet *fz[5] = {&FK1, &FT, &FU, &FT0, &FTZ};
    for (int z = 0; z < 5; z++)
      for (int c = 0; c < fz[z]->n; c++)
        for (int q = 0; q < fz[z]->f[c].ncl; q++)
          for (int a = 0; a < fz[z]->f[c].len[q]; a++)
            if (fz[z]->f[c].at[q][a] / 4 > g_maxslot) g_maxslot = fz[z]->f[c].at[q][a] / 4;
  }
  if (g_maxslot >= NSLOT) g_maxslot = NSLOT - 1;
  g_tmpf = realloc(g_tmpf, sizeof(CTMF) * (g_maxtmp > 0 ? g_maxtmp : 1));
  memset(g_tmpf, 0, sizeof(CTMF) * (g_maxtmp > 0 ? g_maxtmp : 1));
  g_tmph = realloc(g_tmph, sizeof(H) * (g_maxtmp > 0 ? g_maxtmp : 1));
  memset(g_tmph, 0, sizeof(H) * (g_maxtmp > 0 ? g_maxtmp : 1));
  g_maxtmpf = g_maxtmp;
  g_cstf = realloc(g_cstf, sizeof(CTMF) * (g_ncst > 0 ? g_ncst : 1));
  g_csth = realloc(g_csth, sizeof(H) * (g_ncst > 0 ? g_ncst : 1));
  for (int i = 0; i < g_ncst; i++) {
    if (c2f_all(&g_cstf[i], &g_cst[i])) { g_csth[i].f = NULL; g_csth[i].b = &g_cst[i]; }
    else { g_csth[i].f = &g_cstf[i]; g_csth[i].b = NULL; }
    g_cstf[i].re.ep = EPC; g_cstf[i].im.ep = EPC;
  }
  g_ncstf = g_ncst;
  if (c2f_all(&C9F, &C9)) { g_c9h.f = NULL; g_c9h.b = &C9; } else { g_c9h.f = &C9F; g_c9h.b = NULL; }
  if (c2f_all(&C10F, &C10)) { g_c10h.f = NULL; g_c10h.b = &C10; } else { g_c10h.f = &C10F; g_c10h.b = NULL; }
  C9F.re.ep = C9F.im.ep = C10F.re.ep = C10F.im.ep = EPC;
  return 0;
}

static CtxF XF;
static int g_fast_on = 1;

static Prog *g_lastP = NULL;
static int g_lastupto = 0;
static void evh_run(Prog *P, int from, int to) { if (!g_lazy) run_steps_h(P, from, to, &XF); g_lastP = P; g_lastupto = to; }
static int evh_form(Prog *P, Form *f, int upto) { return g_lazy ? form_okd(P, f, upto, &XF) : form_okh(f, &XF); }
static H evh_slot(Prog *P, int s, int upto) { return g_lazy ? demand(P, s, upto, &XF) : g_envh[s]; }
void tw_set_lazy(int on) { g_lazy = (on && g_lazy_ok) ? 1 : 0; }

static void envh_reset(int ninit, int k) {
  for (int s = 0; s <= g_maxslot; s++) g_envh[s] = HNONE;
  H z = {&ZCF, NULL};
  for (int s = 0; s < ninit; s++) g_envh[s] = z;
  for (int i = 0; i < g_nouts; i++) { if (g_litfit[i]) { g_envh[g_outs[i]].f = &g_litsf[i]; g_envh[g_outs[i]].b = NULL; }
                                      else { g_envh[g_outs[i]].f = NULL; g_envh[g_outs[i]].b = &g_lits[i]; } }
  g_envh[8] = g_c8h; g_envh[9] = g_c9h; g_envh[10] = g_c10h;
  if (k == 4) g_envh[12] = g_c12h;
  g_poison = 0;
  g_evid++;
}

static void ctx_from_box(int k) { ctx_set(&XC, k, BH); }

static int hyb_prep(int k) {
  if (!g_fast_on) return 0;
  if (ctxf_set(&XF, k, BH)) return 0;
  if (c2f_all(&C8F, &C8)) { g_c8h.f = NULL; g_c8h.b = &C8; } else { g_c8h.f = &C8F; g_c8h.b = NULL; }
  if (k == 4) { if (c2f_all(&C12F, &C12)) { g_c12h.f = NULL; g_c12h.b = &C12; } else { g_c12h.f = &C12F; g_c12h.b = NULL; } }
  return 1;
}

void tw_set_fast(int on) { g_fast_on = on; }

int tw_set_lits(const char *txt) {
  g_p = txt;
  for (int i = 0; i < g_nouts; i++) {
    TM *ts[2] = {&g_lits[i].re, &g_lits[i].im};
    for (int u = 0; u < 2; u++) {
      TM *a = ts[u];
      char b[256];
      tm_zero(a);
      tok(b, sizeof b); mpz_set_str(a->c, b, 10);
      tok(b, sizeof b); mpz_set_str(a->l[0], b, 10);
      tok(b, sizeof b); mpz_set_str(a->l[1], b, 10);
      tok(b, sizeof b); mpz_set_str(a->Q[0], b, 10);
      tok(b, sizeof b); mpz_set_str(a->Q[1], b, 10);
      tok(b, sizeof b); mpz_set_str(a->Q[4], b, 10);
      if (!tok(b, sizeof b)) return -1;
      mpz_set_str(a->e, b, 10);
      a->ep = 0;
    }
    g_litfit[i] = !c2f_all(&g_litsf[i], &g_lits[i]);
    g_litsf[i].re.ep = 0; g_litsf[i].im.ep = 0;
  }
  return 0;
}

int tw_k1(const char *box3, char *out) {
  if (parse_box(box3, 3, BC, BH)) return -1;
  ctx_from_box(3);
  set_special((const mpz_t *)BC, 3);
  if (hyb_prep(3)) {
    g_curprog = 0;
    envh_reset(94, 3);
    evh_run(&PK1, 0, PK1.n);
    for (int c = 0; c < FK1.n; c++) out[c] = evh_form(&PK1, &FK1.f[c], PK1.n) ? '1' : '0';
    out[FK1.n] = 0;
    g_st_hyb[0]++; g_last_fast = 1; g_last_k = 3;
    return 0;
  }
  env_reset(94, 3);
  run_steps(&PK1, 0, PK1.n, &XC);
  for (int c = 0; c < FK1.n; c++) out[c] = form_ok(&FK1.f[c], &XC) ? '1' : '0';
  out[FK1.n] = 0;
  g_st_gmp[0]++; g_last_fast = 0; g_last_k = 3;
  return 0;
}

int tw_tz(const char *box3) {
  if (parse_box(box3, 3, BC, BH)) return -1;
  ctx_from_box(3);
  set_special((const mpz_t *)BC, 3);
  if (hyb_prep(3)) {
    g_curprog = 3;
    envh_reset(94, 3);
    evh_run(&PTZ, 0, PTZ.n);
    g_st_hyb[4]++; g_last_fast = 1; g_last_k = 3;
    for (int c = 0; c < FTZ.n; c++) if (!evh_form(&PTZ, &FTZ.f[c], PTZ.n)) return 0;
    return 1;
  }
  env_reset(94, 3);
  run_steps(&PTZ, 0, PTZ.n, &XC);
  g_st_gmp[4]++; g_last_fast = 0; g_last_k = 3;
  for (int c = 0; c < FTZ.n; c++) if (!form_ok(&FTZ.f[c], &XC)) return 0;
  return 1;
}

static char *put_mpz(char *o, char *end, const mpz_t x) {
  size_t need = mpz_sizeinbase(x, 10) + 2;
  if (o + need + 1 >= end) return NULL;
  mpz_get_str(o, 10, x);
  o += strlen(o);
  *o++ = ' ';
  return o;
}

long tw_partA(const char *box3, char *out, long cap) {
  static const int QI3[6] = {0, 1, 2, 4, 5, 7};
  if (parse_box(box3, 3, BC, BH)) return -1;
  ctx_from_box(3);
  set_special((const mpz_t *)BC, 3);
  if (hyb_prep(3)) {
    g_curprog = 1;
    envh_reset(94, 3);
    evh_run(&PA, 0, PA.n);
    for (int i = 0; i < g_nmid; i++) {
      H z = evh_slot(&PA, g_mid[i], PA.n);
      g_midok[i] = (z.f || z.b);
      if (!g_midok[i]) continue;
      TM *dst[2] = {&g_mids[i].re, &g_mids[i].im};
      for (int u = 0; u < 2; u++) {
        tm_zero(dst[u]);
        if (z.f) f2tm_k(dst[u], u ? &z.f->im : &z.f->re, 3, 6, QI3);
        else {
          TM *src = u ? &z.b->im : &z.b->re;
          mpz_set(dst[u]->c, src->c); mpz_set(dst[u]->e, src->e);
          for (int t = 0; t < 3; t++) mpz_set(dst[u]->l[t], src->l[t]);
          for (int q = 0; q < 6; q++) mpz_set(dst[u]->Q[QI3[q]], src->Q[QI3[q]]);
        }
        mpz_add_ui(dst[u]->e, dst[u]->e, (unsigned long)g_margin);
        dst[u]->ep = 0;
      }
    }
    g_st_hyb[1]++; g_last_fast = 1; g_last_k = 3;
  } else {
    env_reset(94, 3);
    run_steps(&PA, 0, PA.n, &XC);
    for (int i = 0; i < g_nmid; i++) {
      CTM *z = g_env[g_mid[i]];
      g_midok[i] = z != NULL;
      if (!z) continue;
      TM *src[2] = {&z->re, &z->im}, *dst[2] = {&g_mids[i].re, &g_mids[i].im};
      for (int u = 0; u < 2; u++) {
        tm_zero(dst[u]);
        mpz_set(dst[u]->c, src[u]->c);
        for (int t = 0; t < 3; t++) mpz_set(dst[u]->l[t], src[u]->l[t]);
        for (int q = 0; q < 6; q++) mpz_set(dst[u]->Q[QI3[q]], src[u]->Q[QI3[q]]);
        mpz_add_ui(dst[u]->e, src[u]->e, (unsigned long)g_margin);
        dst[u]->ep = 0;
      }
    }
    g_st_gmp[1]++; g_last_fast = 0; g_last_k = 3;
  }
  char *o = out, *end = out + cap;
  for (int s = 0; s < NSLOT; s++) g_have[s] = 0;
  for (int i = 0; i < g_nmid; i++) {
    if (!g_midok[i]) continue;
    int m = g_mid[i];
    g_have[m] = 1;
    g_midfit[i] = !c2f_all(&g_midsf[i], &g_mids[i]);
    g_midsf[i].re.ep = 0; g_midsf[i].im.ep = 0;
    TM *dst[2] = {&g_mids[i].re, &g_mids[i].im};
    if (o + 16 >= end) return -1;
    o += sprintf(o, "%d ", m);
    for (int u = 0; u < 2; u++) {
      if (!(o = put_mpz(o, end, dst[u]->c))) return -1;
      for (int t = 0; t < 3; t++) if (!(o = put_mpz(o, end, dst[u]->l[t]))) return -1;
      for (int q = 0; q < 6; q++) if (!(o = put_mpz(o, end, dst[u]->Q[QI3[q]]))) return -1;
      if (!(o = put_mpz(o, end, dst[u]->e))) return -1;
    }
    if (o + 2 >= end) return -1;
    *o++ = '\n';
  }
  *o = 0;
  return (long)(o - out);
}

static const char *g_mask;
static int g_rdok_B, g_rdok_B1;

static int qok_box(int which) {
  if (which == 0) {
    if (!g_rdok_B1) return 0;
  } else {
    if (!g_rdok_B) return 0;
  }
  ctx_from_box(4);
  set_special((const mpz_t *)BC, 4);
  if (hyb_prep(4)) {
    g_curprog = 2;
    envh_reset(g_n2, 4);
    for (int i = 0; i < g_nmid; i++) if (g_midok[i]) {
      if (g_midfit[i]) { g_envh[g_mid[i]].f = &g_midsf[i]; g_envh[g_mid[i]].b = NULL; }
      else { g_envh[g_mid[i]].f = NULL; g_envh[g_mid[i]].b = &g_mids[i]; }
    }
    g_st_hyb[2 + which]++; g_last_fast = 1; g_last_k = 4;
    if (which == 0) {
      evh_run(&PB, 0, g_nb1);
      int ok = 1;
      for (int c = 0; c < FT0.n; c++) { if (g_mask[c] == '1') continue; if (!evh_form(&PB, &FT0.f[c], g_nb1)) { ok = 0; break; } }
      if (ok) return 2;
      if (!g_rdok_B) return 0;
      evh_run(&PB, g_nb1, PB.n);
      for (int c = 0; c < FT.n; c++) { if (g_mask[c] == '1') continue; if (!evh_form(&PB, &FT.f[c], PB.n)) return 0; }
      return 1;
    }
    evh_run(&PB, 0, PB.n);
    for (int c = 0; c < FU.n; c++) { if (g_mask[c] == '1') continue; if (!evh_form(&PB, &FU.f[c], PB.n)) return 0; }
    return 1;
  }
  g_st_gmp[2 + which]++; g_last_fast = 0; g_last_k = 4;
  env_reset(g_n2, 4);
  for (int i = 0; i < g_nmid; i++) if (g_midok[i]) g_env[g_mid[i]] = &g_mids[i];
  if (which == 0) {
    run_steps(&PB, 0, g_nb1, &XC);
    int ok = 1;
    for (int c = 0; c < FT0.n; c++) { if (g_mask[c] == '1') continue; if (!form_ok(&FT0.f[c], &XC)) { ok = 0; break; } }
    if (ok) return 2;
    if (!g_rdok_B) return 0;
    run_steps(&PB, g_nb1, PB.n, &XC);
    for (int c = 0; c < FT.n; c++) { if (g_mask[c] == '1') continue; if (!form_ok(&FT.f[c], &XC)) return 0; }
    return 1;
  }
  run_steps(&PB, 0, PB.n, &XC);
  for (int c = 0; c < FU.n; c++) { if (g_mask[c] == '1') continue; if (!form_ok(&FU.f[c], &XC)) return 0; }
  return 1;
}

static char *g_to, *g_tend;
static long g_nfail;
static int g_dmax;
static int rec_tree(int which, i128 *c, i128 *h, int depth, int rot) {
  for (int t = 0; t < 4; t++) { i2z(BC[t], c[t]); i2z(BH[t], h[t]); }
  if (g_to + 4 >= g_tend) return -1;
  int r = qok_box(which);
  if (r) { *g_to++ = r == 2 ? 'F' : 'L'; return 0; }
  if (depth >= g_dmax) { *g_to++ = 'X'; g_nfail++; return 0; }
  int dm = 3;
  (void)rot;
  *g_to++ = 'N'; *g_to++ = (char)('0' + dm);
  i128 cl[4], hl[4], cr[4], hr[4];
  memcpy(cl, c, sizeof cl); memcpy(hl, h, sizeof hl); memcpy(cr, c, sizeof cr); memcpy(hr, h, sizeof hr);
  i128 hd = h[dm] >> 1;
  cl[dm] = c[dm] - h[dm] + hd; hl[dm] = hd;
  cr[dm] = c[dm] + hd; hr[dm] = h[dm] - hd;
  if (rec_tree(which, cl, hl, depth + 1, rot + 1)) return -1;
  if (rec_tree(which, cr, hr, depth + 1, rot + 1)) return -1;
  return 0;
}

static int parse_i128(const char **pp, i128 *v) {
  const char *p = *pp;
  while (*p == ' ') p++;
  int neg = 0;
  if (*p == '-') { neg = 1; p++; }
  if (*p < '0' || *p > '9') return -1;
  u128 u = 0;
  int nd = 0;
  while (*p >= '0' && *p <= '9') {
    if (++nd > 37) return -1;
    u = u * 10 + (unsigned)(*p - '0');
    p++;
  }
  *v = neg ? -(i128)u : (i128)u;
  *pp = p;
  return 0;
}

static void rd_check(void) {
  g_rdok_B1 = 1; for (int i = 0; i < g_nrdB1; i++) if (!g_have[g_rdB1[i]]) { g_rdok_B1 = 0; break; }
  g_rdok_B = 1; for (int i = 0; i < g_nrdB; i++) if (!g_have[g_rdB[i]]) { g_rdok_B = 0; break; }
}

long tw_tree(int which, const char *box4, const char *mask, int dmax, char *out, long cap, long *nfail) {
  i128 c[4], h[4];
  const char *p = box4;
  for (int t = 0; t < 4; t++) if (parse_i128(&p, &c[t])) return -1;
  for (int t = 0; t < 4; t++) if (parse_i128(&p, &h[t])) return -1;
  g_mask = mask;
  rd_check();
  g_to = out; g_tend = out + cap; g_nfail = 0; g_dmax = dmax;
  if (rec_tree(which, c, h, 0, 0)) return -1;
  *g_to = 0;
  *nfail = g_nfail;
  return (long)(g_to - out);
}

long tw_dump(int k, char *out, long cap) {
  static const int PL4[10] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9};
  const int *pl = k == 4 ? PL4 : (k == 3 ? PL3 : PL2);
  int np = k == 4 ? 10 : (k == 3 ? 6 : 3);
  char *o = out, *end = out + cap;
  if (g_last_fast && g_lazy && g_lastP) demand_all(g_lastP, g_lastupto, &XF);
  mpz_t v; mpz_init(v);
  for (int s = 0; s < NSLOT; s++) {
    CTMF *zf = NULL; CTM *zb = NULL;
    if (g_last_fast) { if (s > g_maxslot) break; zf = g_envh[s].f; zb = g_envh[s].b; } else zb = g_env[s];
    if (!zf && !zb) continue;
    if (o + 32 >= end) { mpz_clear(v); return -1; }
    o += sprintf(o, "%d ", s);
    for (int u = 0; u < 2; u++) {
      if (zf) {
        TMF *a = u ? &zf->im : &zf->re;
        i2z(v, a->c); if (!(o = put_mpz(o, end, v))) { mpz_clear(v); return -1; }
        for (int t = 0; t < k; t++) { i2z(v, a->l[t]); if (!(o = put_mpz(o, end, v))) { mpz_clear(v); return -1; } }
        for (int q = 0; q < np; q++) { i2z(v, a->Q[pl[q]]); if (!(o = put_mpz(o, end, v))) { mpz_clear(v); return -1; } }
        i2z(v, a->e); if (!(o = put_mpz(o, end, v))) { mpz_clear(v); return -1; }
      } else {
        TM *a = u ? &zb->im : &zb->re;
        if (!(o = put_mpz(o, end, a->c))) { mpz_clear(v); return -1; }
        for (int t = 0; t < k; t++) if (!(o = put_mpz(o, end, a->l[t]))) { mpz_clear(v); return -1; }
        for (int q = 0; q < np; q++) if (!(o = put_mpz(o, end, a->Q[pl[q]]))) { mpz_clear(v); return -1; }
        if (!(o = put_mpz(o, end, a->e))) { mpz_clear(v); return -1; }
      }
    }
    *o++ = '\n';
  }
  *o = 0;
  mpz_clear(v);
  return (long)(o - out);
}

int tw_qok(int which, const char *box4, const char *mask) {
  if (parse_box(box4, 4, BC, BH)) return -1;
  g_mask = mask;
  rd_check();
  return qok_box(which);
}

long tw_stats(char *out, long cap) {
  long n = (long)snprintf(out, (size_t)cap, "hyb k1 %ld pA %ld Bt %ld Bu %ld tz %ld | gmp k1 %ld pA %ld Bt %ld Bu %ld tz %ld | "
                        "ops fast/gmp k1 %ld/%ld A %ld/%ld B %ld/%ld tz %ld/%ld",
                        g_st_hyb[0], g_st_hyb[1], g_st_hyb[2], g_st_hyb[3], g_st_hyb[4],
                        g_st_gmp[0], g_st_gmp[1], g_st_gmp[2], g_st_gmp[3], g_st_gmp[4],
                        g_nfop[0], g_nbop[0], g_nfop[1], g_nbop[1], g_nfop[2], g_nbop[2], g_nfop[3], g_nbop[3]);
  if (g_bitsdiag) {
    n += snprintf(out + n, (size_t)(cap - n), " | gmp result bits/16:");
    for (int i = 0; i < 32 && n < cap - 24; i++) if (g_bitsh[i]) n += snprintf(out + n, (size_t)(cap - n), " %d:%ld", i * 16, g_bitsh[i]);
    n += snprintf(out + n, (size_t)(cap - n), " | operand A bits/16:");
    for (int i = 0; i < 32 && n < cap - 24; i++) if (g_bitsa[i]) n += snprintf(out + n, (size_t)(cap - n), " %d:%ld", i * 16, g_bitsa[i]);
    n += snprintf(out + n, (size_t)(cap - n), " | B steps with GMP ops (step:count):");
    for (int i = 0; i < 2048 && n < cap - 24; i++) if (g_stepgmp[2][i]) n += snprintf(out + n, (size_t)(cap - n), " %d:%ld", i, g_stepgmp[2][i]);
    n += snprintf(out + n, (size_t)(cap - n), " | B steps with GMP-form results (step:count):");
    for (int i = 0; i < 2048 && n < cap - 24; i++) if (g_stepbig[2][i]) n += snprintf(out + n, (size_t)(cap - n), " %d:%ld", i, g_stepbig[2][i]);
  }
  return n;
}
void tw_set_diag(int on) { g_bitsdiag = on; }
