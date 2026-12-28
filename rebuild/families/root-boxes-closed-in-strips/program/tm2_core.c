#include <stdio.h>
#include <gmp.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#define KMAX 8
#define PMAX (KMAX * (KMAX + 1) / 2)
#define NSLOT 4096
#define LINEMAX (1 << 24)
static int K = 4, KL = 2, N0 = 120, ROOTFREE = 0, NP = 10, KX = 4;
static int PS[PMAX], PT[PMAX];
static int PIDX[KMAX + 1][KMAX][KMAX];
static mpz_t SC, SC2, HALF, OMGN;
static void set_dims(int k) {
  K = k;
  NP = 0;
  for (int s = 0; s < k; s++)
    for (int t = s; t < k; t++) {
      PS[NP] = s;
      PT[NP] = t;
      NP++;
    }
}
static void die(const char *m) {
  fprintf(stderr, "tm2core: %s\n", m);
  exit(2);
}
typedef struct {
  mpz_t c, l[KMAX], Q[PMAX], e;
} TM;
typedef struct {
  TM re, im;
} CT;
static void tm_init(TM *x) {
  mpz_init(x->c);
  for (int i = 0; i < KMAX; i++) mpz_init(x->l[i]);
  for (int i = 0; i < PMAX; i++) mpz_init(x->Q[i]);
  mpz_init(x->e);
}
static void ct_init(CT *z) {
  tm_init(&z->re);
  tm_init(&z->im);
}
static void tm_set(TM *z, const TM *x) {
  if (z == x) return;
  mpz_set(z->c, x->c);
  for (int i = 0; i < K; i++) mpz_set(z->l[i], x->l[i]);
  for (int p = 0; p < NP; p++) mpz_set(z->Q[p], x->Q[p]);
  mpz_set(z->e, x->e);
}
static void ct_set(CT *z, const CT *x) {
  tm_set(&z->re, &x->re);
  tm_set(&z->im, &x->im);
}
static void tm_const(TM *z, const mpz_t v) {
  mpz_set(z->c, v);
  for (int i = 0; i < K; i++) mpz_set_ui(z->l[i], 0);
  for (int p = 0; p < NP; p++) mpz_set_ui(z->Q[p], 0);
  mpz_set_ui(z->e, 0);
}
static void tm_zero(TM *z) {
  mpz_set_ui(z->c, 0);
  for (int i = 0; i < K; i++) mpz_set_ui(z->l[i], 0);
  for (int p = 0; p < NP; p++) mpz_set_ui(z->Q[p], 0);
  mpz_set_ui(z->e, 0);
}
static void tm_add(TM *z, const TM *a, const TM *b, int sub) {
  if (sub) {
    mpz_sub(z->c, a->c, b->c);
    for (int i = 0; i < K; i++) mpz_sub(z->l[i], a->l[i], b->l[i]);
    for (int p = 0; p < NP; p++) mpz_sub(z->Q[p], a->Q[p], b->Q[p]);
  } else {
    mpz_add(z->c, a->c, b->c);
    for (int i = 0; i < K; i++) mpz_add(z->l[i], a->l[i], b->l[i]);
    for (int p = 0; p < NP; p++) mpz_add(z->Q[p], a->Q[p], b->Q[p]);
  }
  mpz_add(z->e, a->e, b->e);
}
static void tm_neg(TM *z, const TM *a) {
  mpz_neg(z->c, a->c);
  for (int i = 0; i < K; i++) mpz_neg(z->l[i], a->l[i]);
  for (int p = 0; p < NP; p++) mpz_neg(z->Q[p], a->Q[p]);
  if (z != a) mpz_set(z->e, a->e);
}
static mpz_t H[KMAX], HH[PMAX], HSUM, QSUM;
static mpz_t A1, A2, A3, A4;
static void linmag(mpz_t out, const TM *T) {
  mpz_set_ui(A1, 0);
  for (int t = 0; t < K; t++)
    if (mpz_sgn(T->l[t])) {
      mpz_abs(A2, T->l[t]);
      mpz_addmul(A1, A2, H[t]);
    }
  mpz_cdiv_q_2exp(out, A1, 80);
}
static void quadmag(mpz_t out, const TM *T) {
  mpz_set_ui(A1, 0);
  for (int p = 0; p < NP; p++)
    if (mpz_sgn(T->Q[p])) {
      mpz_abs(A2, T->Q[p]);
      mpz_addmul(A1, A2, HH[p]);
    }
  mpz_cdiv_q_2exp(out, A1, 160);
}
static void tdev(mpz_t out, const TM *T) {
  mpz_t q;
  mpz_init(q);
  linmag(out, T);
  quadmag(q, T);
  mpz_add(out, out, q);
  mpz_add(out, out, T->e);
  mpz_clear(q);
}
static void tmag(mpz_t out, const TM *T) {
  tdev(out, T);
  mpz_abs(A3, T->c);
  mpz_add(out, out, A3);
}
static mpz_t MLA, MLB, MQA, MQB, MR, MT;
static mpz_t CML[4], CMQ[4];
static void tm_mul_m(TM *z, const TM *a, const TM *b, const mpz_t la, const mpz_t qa, const mpz_t lb, const mpz_t qb);
static void tm_mul(TM *z, const TM *a, const TM *b) {
  linmag(MLA, a);
  linmag(MLB, b);
  quadmag(MQA, a);
  quadmag(MQB, b);
  tm_mul_m(z, a, b, MLA, MQA, MLB, MQB);
}
static void tm_mul_m(TM *z, const TM *a, const TM *b, const mpz_t la, const mpz_t qa, const mpz_t lb, const mpz_t qb) {
  mpz_mul(MT, a->c, b->c);
  mpz_fdiv_q_2exp(z->c, MT, 80);
  for (int t = 0; t < K; t++) {
    mpz_mul(MT, a->c, b->l[t]);
    mpz_addmul(MT, b->c, a->l[t]);
    mpz_fdiv_q_2exp(z->l[t], MT, 80);
  }
  for (int p = 0; p < NP; p++) {
    int s = PS[p], t = PT[p];
    mpz_mul(MT, a->c, b->Q[p]);
    mpz_addmul(MT, b->c, a->Q[p]);
    mpz_addmul(MT, a->l[s], b->l[t]);
    if (s != t) mpz_addmul(MT, a->l[t], b->l[s]);
    mpz_fdiv_q_2exp(z->Q[p], MT, 80);
  }
  mpz_abs(MT, a->c);
  mpz_mul(MR, MT, b->e);
  mpz_abs(MT, b->c);
  mpz_addmul(MR, MT, a->e);
  mpz_add(A3, la, qa);
  mpz_add(A3, A3, a->e);
  mpz_add(A4, lb, qb);
  mpz_add(A4, A4, b->e);
  mpz_addmul(MR, A3, A4);
  mpz_submul(MR, la, lb);
  mpz_cdiv_q_2exp(z->e, MR, 80);
  mpz_add_ui(z->e, z->e, 1);
  mpz_add(z->e, z->e, HSUM);
  mpz_add(z->e, z->e, QSUM);
}
static TM MU1, MU2;
static CT CMO;
static void ct_mul(CT *out, const CT *x, const CT *y) {
  linmag(CML[0], &x->re);
  quadmag(CMQ[0], &x->re);
  linmag(CML[1], &x->im);
  quadmag(CMQ[1], &x->im);
  linmag(CML[2], &y->re);
  quadmag(CMQ[2], &y->re);
  linmag(CML[3], &y->im);
  quadmag(CMQ[3], &y->im);
  tm_mul_m(&MU1, &x->re, &y->re, CML[0], CMQ[0], CML[2], CMQ[2]);
  tm_mul_m(&MU2, &x->im, &y->im, CML[1], CMQ[1], CML[3], CMQ[3]);
  tm_add(&CMO.re, &MU1, &MU2, 1);
  tm_mul_m(&MU1, &x->re, &y->im, CML[0], CMQ[0], CML[3], CMQ[3]);
  tm_mul_m(&MU2, &x->im, &y->re, CML[1], CMQ[1], CML[2], CMQ[2]);
  tm_add(&CMO.im, &MU1, &MU2, 0);
  ct_set(out, &CMO);
}
static void ct_add(CT *z, const CT *a, const CT *b, int sub) {
  tm_add(&z->re, &a->re, &b->re, sub);
  tm_add(&z->im, &a->im, &b->im, sub);
}
static void ct_neg(CT *z, const CT *a) {
  tm_neg(&z->re, &a->re);
  tm_neg(&z->im, &a->im);
}
static void ct_cst(CT *z, const mpz_t re, const mpz_t im) {
  tm_const(&z->re, re);
  tm_const(&z->im, im);
}
static mpz_t RR, RI, RHO, R1, R2, R3;
static void rcen(mpz_t rr, mpz_t ri, const CT *z) {
  mpz_mul(R1, z->re.c, z->re.c);
  mpz_addmul(R1, z->im.c, z->im.c);
  if (mpz_sgn(R1) == 0) {
    mpz_set_ui(rr, 0);
    mpz_set_ui(ri, 0);
    return;
  }
  mpz_mul(R2, SC2, z->re.c);
  mpz_fdiv_q(rr, R2, R1);
  mpz_mul(R2, SC2, z->im.c);
  mpz_neg(R2, R2);
  mpz_fdiv_q(ri, R2, R1);
}
static CT CD1, CD2, CDd, CRY, CRT;
static void cdef(CT *out, const CT *z, const mpz_t rr, const mpz_t ri) {
  ct_cst(&CD1, rr, ri);
  ct_mul(&CD2, z, &CD1);
  mpz_set_ui(R3, 0);
  ct_cst(&CD1, SC, R3);
  ct_add(out, &CD1, &CD2, 1);
}
static void cmagd(mpz_t out, const CT *d) {
  mpz_t t;
  mpz_init(t);
  tmag(out, &d->re);
  tmag(t, &d->im);
  mpz_add(out, out, t);
  mpz_clear(t);
}
static int crecip(CT *out, const CT *z) {
  mpz_t rr, ri, rho, ex;
  mpz_inits(rr, ri, rho, ex, NULL);
  rcen(rr, ri, z);
  cdef(&CDd, z, rr, ri);
  cmagd(rho, &CDd);
  int ok = mpz_cmp(rho, SC) < 0;
  if (ok) {
    mpz_set_ui(R3, 0);
    ct_cst(&CD1, SC, R3);
    ct_add(&CRT, &CD1, &CDd, 0);
    ct_cst(&CD1, rr, ri);
    ct_mul(&CRY, &CD1, &CRT);
    mpz_abs(R1, rr);
    mpz_abs(R2, ri);
    mpz_add(R1, R1, R2);
    mpz_mul(R1, R1, rho);
    mpz_mul(R1, R1, rho);
    mpz_sub(R2, SC, rho);
    mpz_mul(R2, R2, SC);
    mpz_cdiv_q(ex, R1, R2);
    mpz_add_ui(ex, ex, 1);
    ct_set(out, &CRY);
    mpz_add(out->re.e, out->re.e, ex);
    mpz_add(out->im.e, out->im.e, ex);
  }
  mpz_clears(rr, ri, rho, ex, NULL);
  return ok;
}
static void isqrt0(mpz_t out, const mpz_t n) {
  if (mpz_sgn(n) <= 0)
    mpz_set_ui(out, 0);
  else
    mpz_sqrt(out, n);
}
static CT CQ1, CQ2, CQ3, CQtwo, CQinv, CQsqd, CQy;
static int csqrtT(CT *out, const CT *z) {
  mpz_t N, re, im, t, r2r, r2i, rho, m, D, ex;
  mpz_inits(N, re, im, t, r2r, r2i, rho, m, D, ex, NULL);
  int ok = 0;
  mpz_mul(t, z->re.c, z->re.c);
  mpz_addmul(t, z->im.c, z->im.c);
  isqrt0(N, t);
  mpz_add(t, N, z->re.c);
  mpz_mul(t, t, SC);
  mpz_fdiv_q_2exp(t, t, 1);
  isqrt0(re, t);
  mpz_sub(t, N, z->re.c);
  mpz_mul(t, t, SC);
  mpz_fdiv_q_2exp(t, t, 1);
  isqrt0(im, t);
  if (mpz_sgn(z->im.c) < 0) mpz_neg(im, im);
  mpz_mul_2exp(t, re, 1);
  mpz_mul_2exp(D, im, 1);
  ct_cst(&CQtwo, t, D);
  rcen(r2r, r2i, &CQtwo);
  cdef(&CDd, &CQtwo, r2r, r2i);
  cmagd(rho, &CDd);
  mpz_abs(t, re);
  mpz_abs(D, im);
  mpz_add(m, t, D);
  mpz_fdiv_q_2exp(m, m, 1);
  if (mpz_cmp(rho, SC) < 0 && mpz_sgn(m) > 0) {
    ct_cst(&CQ1, re, im);
    ct_mul(&CQ2, &CQ1, &CQ1);
    ct_add(&CQsqd, z, &CQ2, 1);
    if (!crecip(&CQinv, &CQtwo)) die("csqrtT: crecip(two) failed after the precheck");
    ct_mul(&CQ3, &CQsqd, &CQinv);
    ct_add(&CQy, &CQ1, &CQ3, 0);
    cmagd(D, &CQsqd);
    mpz_mul(t, D, D);
    mpz_mul(t, t, SC2);
    mpz_mul(ex, m, m);
    mpz_mul(ex, ex, m);
    mpz_mul_2exp(ex, ex, 1);
    mpz_cdiv_q(ex, t, ex);
    mpz_add_ui(ex, ex, 1);
    mpz_add(CQy.re.e, CQy.re.e, ex);
    mpz_add(CQy.im.e, CQy.im.e, ex);
    tdev(t, &CQy.re);
    if (mpz_cmp(t, CQy.re.c) < 0) {
      ct_set(out, &CQy);
      ok = 1;
    }
  }
  mpz_clears(N, re, im, t, r2r, r2i, rho, m, D, ex, NULL);
  return ok;
}
typedef struct {
  char op;
  int a, b, slot;
  mpz_t re, im;
} NODE;
typedef struct {
  int slot, kind, root, src;
  int nread, *reads;
} STEP;
typedef struct {
  int used, id, nst;
  STEP *st;
  NODE *nd;
  int nnd, cap;
} PROGC;
#define NPROG 16
static PROGC PROGS[NPROG];
static char *LINE;
static char *tok_next(char **p) {
  char *s = *p;
  while (*s == ' ' || *s == '\t') s++;
  if (!*s || *s == '\n') return NULL;
  char *t = s;
  while (*s && *s != ' ' && *s != '\t' && *s != '\n') s++;
  if (*s) *s++ = 0;
  *p = s;
  return t;
}
static long tok_long(char **p) {
  char *t = tok_next(p);
  if (!t) die("missing integer");
  return strtol(t, NULL, 10);
}
static void tok_mpz(char **p, mpz_t z) {
  char *t = tok_next(p);
  if (!t) die("missing integer");
  if (mpz_set_str(z, t, 10) != 0) die("bad integer");
}
static int node_new(PROGC *P) {
  if (P->nnd >= P->cap) {
    int old = P->cap;
    P->cap = P->cap ? 2 * P->cap : 1024;
    P->nd = (NODE *)realloc(P->nd, sizeof(NODE) * (size_t)P->cap);
    for (int i = old; i < P->cap; i++) {
      mpz_init(P->nd[i].re);
      mpz_init(P->nd[i].im);
    }
  }
  NODE *x = &P->nd[P->nnd];
  x->op = 0;
  x->a = x->b = x->slot = -1;
  return P->nnd++;
}
static int RD[4096], NRD;
static int parse_tree(PROGC *P, char **p) {
  char *t = tok_next(p);
  if (!t) die("tree");
  int id = node_new(P);
  char op = t[0];
  P->nd[id].op = op;
  switch (op) {
    case 'v': {
      int s = (int)tok_long(p);
      P->nd[id].slot = s;
      if (NRD < 4096) RD[NRD++] = s;
      break;
    }
    case 'c':
      tok_mpz(p, P->nd[id].re);
      tok_mpz(p, P->nd[id].im);
      break;
    case 'k':
      tok_mpz(p, P->nd[id].re);
      mpz_mul(P->nd[id].re, P->nd[id].re, SC);
      mpz_set_ui(P->nd[id].im, 0);
      P->nd[id].op = 'c';
      break;
    case 'i':
      mpz_set_ui(P->nd[id].re, 0);
      mpz_set(P->nd[id].im, SC);
      P->nd[id].op = 'c';
      break;
    case 'n':
    case 'j': {
      int a = parse_tree(P, p);
      P->nd[id].a = a;
      break;
    }
    case 'a':
    case 's':
    case 'm': {
      int a = parse_tree(P, p);
      int b = parse_tree(P, p);
      P->nd[id].a = a;
      P->nd[id].b = b;
      break;
    }
    default: die("tree op");
  }
  return id;
}
static void do_prog(char *p) {
  int id = (int)tok_long(&p), n = (int)tok_long(&p);
  PROGC *P = NULL;
  for (int i = 0; i < NPROG; i++)
    if (PROGS[i].used && PROGS[i].id == id) P = &PROGS[i];
  if (!P)
    for (int i = 0; i < NPROG; i++)
      if (!PROGS[i].used) {
        P = &PROGS[i];
        break;
      }
  if (!P) die("too many programs");
  if (P->used)
    for (int s = 0; s < P->nst; s++) free(P->st[s].reads);
  free(P->st);
  P->used = 1;
  P->id = id;
  P->nst = n;
  P->nnd = 0;
  P->st = (STEP *)calloc((size_t)n, sizeof(STEP));
  for (int s = 0; s < n; s++) {
    char *t = tok_next(&p);
    if (!t || t[0] != 'S') die("step");
    STEP *S = &P->st[s];
    S->slot = (int)tok_long(&p);
    char *kd = tok_next(&p);
    S->kind = kd[0];
    NRD = 0;
    if (kd[0] == 'c') {
      S->root = parse_tree(P, &p);
    } else {
      S->src = (int)tok_long(&p);
      RD[NRD++] = S->src;
    }
    S->nread = NRD;
    S->reads = (int *)malloc(sizeof(int) * (size_t)(NRD + 1));
    memcpy(S->reads, RD, sizeof(int) * (size_t)NRD);
  }
  printf("PROGOK %d\n", id);
  fflush(stdout);
}
typedef struct {
  int used, id, n;
  int slot[256];
  CT *v;
} LITC;
#define NLITS 16
static LITC LITS[NLITS];
static int LITNEXT;
static void read_k_tm(char **p, TM *z, int k) {
  tok_mpz(p, z->c);
  for (int i = 0; i < k; i++) tok_mpz(p, z->l[i]);
  for (int s = 0; s < k; s++)
    for (int t = s; t < k; t++) tok_mpz(p, z->Q[PIDX[k][s][t]]);
  tok_mpz(p, z->e);
}
static void read_kl_tm(char **p, TM *z) { read_k_tm(p, z, KL); }
static void lift_tm(TM *dst, const TM *src, int ksrc) {
  mpz_set(dst->c, src->c);
  for (int s = 0; s < K; s++) {
    if (s < ksrc)
      mpz_set(dst->l[s], src->l[s]);
    else
      mpz_set_ui(dst->l[s], 0);
  }
  for (int q = 0; q < NP; q++) {
    int s = PS[q], t = PT[q];
    if (s < ksrc && t < ksrc)
      mpz_set(dst->Q[q], src->Q[PIDX[ksrc][s][t]]);
    else
      mpz_set_ui(dst->Q[q], 0);
  }
  mpz_set(dst->e, src->e);
}
static void do_lits(char *p) {
  int id = (int)tok_long(&p), n = (int)tok_long(&p);
  if (n > 256) die("LITS n");
  LITC *L = NULL;
  for (int i = 0; i < NLITS; i++)
    if (LITS[i].used && LITS[i].id == id) L = &LITS[i];
  if (!L) {
    L = &LITS[LITNEXT];
    LITNEXT = (LITNEXT + 1) % NLITS;
    if (!L->v) {
      L->v = (CT *)malloc(sizeof(CT) * 256);
      for (int i = 0; i < 256; i++) ct_init(&L->v[i]);
    }
  }
  L->used = 1;
  L->id = id;
  L->n = n;
  for (int i = 0; i < n; i++) {
    L->slot[i] = (int)tok_long(&p);
    read_kl_tm(&p, &L->v[i].re);
    read_kl_tm(&p, &L->v[i].im);
  }
  printf("LITSOK %d\n", id);
  fflush(stdout);
}
static CT *ENV[NSLOT];
static int VALID[NSLOT];
static CT *slot_ct(int k) {
  if (k < 0 || k >= NSLOT) die("slot range");
  if (!ENV[k]) {
    ENV[k] = (CT *)malloc(sizeof(CT));
    ct_init(ENV[k]);
  }
  return ENV[k];
}
#define TMPN 4096
static CT *TMPP;
static void ceval(const PROGC *P, int id, int d) {
  if (d + 3 >= TMPN) die("expression too deep");
  const NODE *x = &P->nd[id];
  CT *z = &TMPP[d];
  switch (x->op) {
    case 'v': ct_set(z, ENV[x->slot]); return;
    case 'c': ct_cst(z, x->re, x->im); return;
    case 'n':
      ceval(P, x->a, d);
      ct_neg(z, z);
      return;
    case 'j':
      ceval(P, x->a, d);
      tm_neg(&z->im, &z->im);
      return;
    case 'a':
    case 's':
    case 'm': {
      ceval(P, x->a, d + 1);
      ceval(P, x->b, d + 2);
      if (x->op == 'm')
        ct_mul(z, &TMPP[d + 1], &TMPP[d + 2]);
      else
        ct_add(z, &TMPP[d + 1], &TMPP[d + 2], x->op == 's');
      return;
    }
  }
  die("ceval op");
}
static void put_tm(const TM *x) {
  putchar(' ');
  mpz_out_str(stdout, 10, x->c);
  for (int i = 0; i < K; i++) {
    putchar(' ');
    mpz_out_str(stdout, 10, x->l[i]);
  }
  for (int q = 0; q < NP; q++) {
    putchar(' ');
    mpz_out_str(stdout, 10, x->Q[q]);
  }
  putchar(' ');
  mpz_out_str(stdout, 10, x->e);
}
static void set_ctx(mpz_t *h) {
  mpz_set_ui(HSUM, 0);
  for (int t = 0; t < K; t++) {
    mpz_set(H[t], h[t]);
    mpz_cdiv_q_2exp(A1, H[t], 80);
    mpz_add(HSUM, HSUM, A1);
    mpz_add_ui(HSUM, HSUM, 1);
  }
  mpz_set_ui(QSUM, 0);
  for (int q = 0; q < NP; q++) {
    mpz_mul(HH[q], H[PS[q]], H[PT[q]]);
    mpz_cdiv_q_2exp(A1, HH[q], 160);
    mpz_add(QSUM, QSUM, A1);
    mpz_add_ui(QSUM, QSUM, 1);
  }
}
static int CSN, CSS[512];
static int K1N = 94;
static mpz_t CSRE[512], CSIM[512];
static int cs_idx(int k) {
  for (int i = 0; i < CSN; i++)
    if (CSS[i] == k) return i;
  return -1;
}
typedef struct {
  int used, id, k, n;
  int slot[512], pois[512];
  CT *v;
} MIDSC;
#define NMIDS 64
static MIDSC MIDS[NMIDS];
static int MIDNEXT;
static void do_mids(char *p) {
  int id = (int)tok_long(&p), k = (int)tok_long(&p), n = (int)tok_long(&p);
  if (n > 512 || k < 1 || k > KMAX) die("MIDS n / k");
  MIDSC *M_ = NULL;
  for (int i = 0; i < NMIDS; i++)
    if (MIDS[i].used && MIDS[i].id == id) M_ = &MIDS[i];
  if (!M_) {
    M_ = &MIDS[MIDNEXT];
    MIDNEXT = (MIDNEXT + 1) % NMIDS;
    if (!M_->v) {
      M_->v = (CT *)malloc(sizeof(CT) * 512);
      for (int i = 0; i < 512; i++) ct_init(&M_->v[i]);
    }
  }
  M_->used = 1;
  M_->id = id;
  M_->k = k;
  M_->n = n;
  for (int i = 0; i < n; i++) {
    M_->slot[i] = (int)tok_long(&p);
    char *t = tok_next(&p);
    if (!t) die("MIDS entry");
    if (t[0] == 'P') {
      M_->pois[i] = 1;
    } else {
      M_->pois[i] = 0;
      read_k_tm(&p, &M_->v[i].re, k);
      read_k_tm(&p, &M_->v[i].im, k);
    }
  }
  printf("MIDSOK %d\n", id);
  fflush(stdout);
}
static void eval_core(PROGC *P, LITC *L, MIDSC *M_, int mode, int k, char *p) {
  set_dims(k);
  CSN = (int)tok_long(&p);
  if (CSN > 512) die("cs");
  for (int i = 0; i < CSN; i++) {
    CSS[i] = (int)tok_long(&p);
    tok_mpz(&p, CSRE[i]);
    tok_mpz(&p, CSIM[i]);
  }
  mpz_t bc[KMAX], bh[KMAX];
  for (int t = 0; t < K; t++) {
    mpz_init(bc[t]);
    mpz_init(bh[t]);
    tok_mpz(&p, bc[t]);
  }
  for (int t = 0; t < K; t++) tok_mpz(&p, bh[t]);
  set_ctx(bh);
  memset(VALID, 0, sizeof VALID);
  mpz_set_ui(A1, 0);
  if (mode == 5) {
    if (K < 3) die("EVAL3: k < 3");
    for (int s = 0; s < K1N; s++) {
      CT *z = slot_ct(s);
      tm_zero(&z->re);
      tm_zero(&z->im);
      VALID[s] = 1;
    }
  }
  for (int s = 0; s < (mode == 5 ? 0 : N0); s++) {
    CT *z = slot_ct(s);
    int ci = cs_idx(s);
    int kind;
    int d = -1;
    if (mode == 4) {
      int ret = (s == 8 || s == 9 || s == 10) || (s == 12 && !ROOTFREE) || ci >= 0;
      if (!ret)
        kind = 0;
      else if (s == 8 || s == 12) {
        kind = 1;
        d = (s == 8) ? KL : KL + 1;
      } else if (s == 9 || s == 10)
        kind = 2;
      else
        kind = 3;
    } else {
      if (s == 8) {
        kind = 1;
        d = KL;
      } else if (s == 9 || s == 10)
        kind = 2;
      else if ((s != 12 || ROOTFREE) && ci >= 0)
        kind = 3;
      else
        kind = 0;
    }
    if (kind == 0) {
      tm_zero(&z->re);
      tm_zero(&z->im);
    } else if (kind == 1) {
      tm_const(&z->re, d < K ? bc[d] : A1);
      if (d < K) mpz_set(z->re.l[d], SC);
      tm_zero(&z->im);
    } else if (kind == 2) {
      mpz_neg(A2, HALF);
      tm_const(&z->re, A2);
      if (s == 9)
        mpz_set(A2, OMGN);
      else
        mpz_neg(A2, OMGN);
      tm_const(&z->im, A2);
      mpz_set_ui(z->re.e, 1);
      mpz_set_ui(z->im.e, 1);
    } else {
      tm_const(&z->re, CSRE[ci]);
      tm_const(&z->im, CSIM[ci]);
    }
    VALID[s] = 1;
  }
  for (int i = 0; i < L->n; i++) {
    int s = L->slot[i];
    CT *z = slot_ct(s);
    lift_tm(&z->re, &L->v[i].re, KL);
    lift_tm(&z->im, &L->v[i].im, KL);
    VALID[s] = 1;
  }
  if (M_) {
    for (int i = 0; i < M_->n; i++) {
      int s = M_->slot[i];
      if (M_->pois[i]) {
        VALID[s] = 0;
        continue;
      }
      CT *z = slot_ct(s);
      lift_tm(&z->re, &M_->v[i].re, M_->k);
      lift_tm(&z->im, &M_->v[i].im, M_->k);
      VALID[s] = 1;
    }
  }
  if (mode == 5) {
    CT *z = slot_ct(8);
    tm_const(&z->re, bc[2]);
    mpz_set(z->re.l[2], SC);
    tm_zero(&z->im);
    VALID[8] = 1;
    for (int s = 9; s <= 10; s++) {
      z = slot_ct(s);
      mpz_neg(A2, HALF);
      tm_const(&z->re, A2);
      if (s == 9)
        mpz_set(A2, OMGN);
      else
        mpz_neg(A2, OMGN);
      tm_const(&z->im, A2);
      mpz_set_ui(z->re.e, 1);
      mpz_set_ui(z->im.e, 1);
      VALID[s] = 1;
    }
    if (K == 4) {
      z = slot_ct(12);
      tm_const(&z->re, bc[3]);
      mpz_set(z->re.l[3], SC);
      tm_zero(&z->im);
      VALID[12] = 1;
    }
    for (int i = 0; i < CSN; i++) {
      z = slot_ct(CSS[i]);
      tm_const(&z->re, CSRE[i]);
      tm_const(&z->im, CSIM[i]);
      VALID[CSS[i]] = 1;
    }
  }
  int npois = 0;
  static int pois[NSLOT];
  for (int si = 0; si < P->nst; si++) {
    const STEP *S = &P->st[si];
    int ok = 1;
    for (int r = 0; r < S->nread; r++) {
      int v = S->reads[r];
      if (v < 0 || v >= NSLOT || !VALID[v] || !ENV[v]) ok = 0;
    }
    CT *z = slot_ct(S->slot);
    if (!ok) {
      VALID[S->slot] = 0;
      pois[npois++] = S->slot;
      continue;
    }
    if (S->kind == 'c') {
      ceval(P, S->root, 0);
      ct_set(z, &TMPP[0]);
      VALID[S->slot] = 1;
    } else {
      int r = S->kind == 'r' ? crecip(&TMPP[0], ENV[S->src]) : csqrtT(&TMPP[0], ENV[S->src]);
      if (r) {
        ct_set(z, &TMPP[0]);
        VALID[S->slot] = 1;
      } else {
        VALID[S->slot] = 0;
        pois[npois++] = S->slot;
      }
    }
  }
  int nw = (int)tok_long(&p);
  printf("R\n");
  for (int i = 0; i < nw; i++) {
    int w = (int)tok_long(&p);
    if (w >= 0 && w < NSLOT && VALID[w] && ENV[w]) {
      printf("V %d", w);
      put_tm(&ENV[w]->re);
      put_tm(&ENV[w]->im);
      putchar('\n');
    } else {
      printf("P %d\n", w);
    }
  }
  printf("Z %d", npois);
  for (int i = 0; i < npois; i++) printf(" %d", pois[i]);
  printf("\nEND\n");
  fflush(stdout);
  for (int t = 0; t < K; t++) {
    mpz_clear(bc[t]);
    mpz_clear(bh[t]);
  }
}
static PROGC *find_prog(int pid) {
  for (int i = 0; i < NPROG; i++)
    if (PROGS[i].used && PROGS[i].id == pid) return &PROGS[i];
  return NULL;
}
static LITC *find_lits(int lid) {
  for (int i = 0; i < NLITS; i++)
    if (LITS[i].used && LITS[i].id == lid) return &LITS[i];
  return NULL;
}
static void do_eval(char *p) {
  int pid = (int)tok_long(&p), lid = (int)tok_long(&p);
  PROGC *P = find_prog(pid);
  LITC *L = find_lits(lid);
  if (!P || !L) die("EVAL: program or literals not loaded");
  eval_core(P, L, NULL, 4, KX, p);
}
static void do_eval2(char *p) {
  int pid = (int)tok_long(&p), lid = (int)tok_long(&p), mid = (int)tok_long(&p), mode = (int)tok_long(&p), k = (int)tok_long(&p);
  PROGC *P = find_prog(pid);
  LITC *L = find_lits(lid);
  if (!P || !L) die("EVAL2: program or literals not loaded");
  MIDSC *M_ = NULL;
  if (mid >= 0) {
    for (int i = 0; i < NMIDS; i++)
      if (MIDS[i].used && MIDS[i].id == mid) M_ = &MIDS[i];
    if (!M_) die("EVAL2: mids not loaded");
  }
  if (k < 1 || k > KMAX || (mode != 3 && mode != 4)) die("EVAL2: mode / k");
  eval_core(P, L, M_, mode, k, p);
}
static void do_eval3(char *p) {
  int pid = (int)tok_long(&p), lid = (int)tok_long(&p), mid = (int)tok_long(&p), k = (int)tok_long(&p), n = (int)tok_long(&p);
  PROGC *P = find_prog(pid);
  LITC *L = find_lits(lid);
  if (!P || !L) die("EVAL3: program or literals not loaded");
  MIDSC *M_ = NULL;
  if (mid >= 0) {
    for (int i = 0; i < NMIDS; i++)
      if (MIDS[i].used && MIDS[i].id == mid) M_ = &MIDS[i];
    if (!M_) die("EVAL3: mids not loaded");
  }
  if (k < 3 || k > 4 || n < 13 || n > NSLOT) die("EVAL3: k / N");
  K1N = n;
  eval_core(P, L, M_, 5, k, p);
}
int main(void) {
  mpz_init(SC);
  mpz_set_ui(SC, 1);
  mpz_mul_2exp(SC, SC, 80);
  mpz_init(SC2);
  mpz_mul(SC2, SC, SC);
  mpz_inits(HALF, OMGN, HSUM, QSUM, A1, A2, A3, A4, MLA, MLB, MQA, MQB, MR, MT, RR, RI, RHO, R1, R2, R3, NULL);
  for (int i = 0; i < KMAX; i++) mpz_init(H[i]);
  for (int i = 0; i < PMAX; i++) mpz_init(HH[i]);
  for (int i = 0; i < 512; i++) {
    mpz_init(CSRE[i]);
    mpz_init(CSIM[i]);
  }
  for (int i = 0; i < 4; i++) {
    mpz_init(CML[i]);
    mpz_init(CMQ[i]);
  }
  tm_init(&MU1);
  tm_init(&MU2);
  ct_init(&CMO);
  ct_init(&CD1);
  ct_init(&CD2);
  ct_init(&CDd);
  ct_init(&CRY);
  ct_init(&CRT);
  ct_init(&CQ1);
  ct_init(&CQ2);
  ct_init(&CQ3);
  ct_init(&CQtwo);
  ct_init(&CQinv);
  ct_init(&CQsqd);
  ct_init(&CQy);
  TMPP = (CT *)malloc(sizeof(CT) * TMPN);
  for (int i = 0; i < TMPN; i++) ct_init(&TMPP[i]);
  LINE = (char *)malloc(LINEMAX);
  for (int k = 1; k <= KMAX; k++) {
    int n = 0;
    for (int s = 0; s < k; s++)
      for (int t = s; t < k; t++) PIDX[k][s][t] = n++;
  }
  printf("READY tm2_core_v4\n");
  fflush(stdout);
  while (fgets(LINE, LINEMAX, stdin)) {
    char *p = LINE;
    char *cmd = tok_next(&p);
    if (!cmd) continue;
    if (!strcmp(cmd, "QUIT")) break;
    if (!strcmp(cmd, "INIT")) {
      KX = (int)tok_long(&p);
      KL = (int)tok_long(&p);
      N0 = (int)tok_long(&p);
      tok_mpz(&p, HALF);
      tok_mpz(&p, OMGN);
      ROOTFREE = (int)tok_long(&p);
      if (KX < 1 || KX > KMAX || KL > KX) die("INIT dims");
      set_dims(KX);
      printf("INITOK %d %d\n", K, NP);
      fflush(stdout);
    } else if (!strcmp(cmd, "PROG")) {
      do_prog(p);
    } else if (!strcmp(cmd, "LITS")) {
      do_lits(p);
    } else if (!strcmp(cmd, "MIDS")) {
      do_mids(p);
    } else if (!strcmp(cmd, "EVAL")) {
      do_eval(p);
    } else if (!strcmp(cmd, "EVAL2")) {
      do_eval2(p);
    } else if (!strcmp(cmd, "EVAL3")) {
      do_eval3(p);
    } else {
      printf("ERR unknown command\n");
      fflush(stdout);
    }
  }
  return 0;
}
