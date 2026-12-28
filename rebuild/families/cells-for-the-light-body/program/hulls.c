/* hulls.c: enclosures of the values of a fixed calculation over one cell.
   A value is an affine form: a polynomial of degree D in the two parameters and t with an error, plus six complex unknowns (each of at most
   the radius that the record gives) times such polynomials, plus a remainder.  Every number is a whole number in units of 2^-S; every step
   rounds outward in the way in which the checking program in Lean does it, so the results agree with it digit by digit.
   Call: hulls CALCULATION; the file has 'KIT D S W middles turned chart inverse', 'PROG n', n operations, 'SLOTS m', m numbers of operations.
   W = number of bits of a coefficient; middles 1 = as they are, units 2^-S, 0 = rounded to units 2^-80; turned 1 = the record gives half the
   sum and half the difference of the two parameters; chart 1 = the second chart (the unknowns 1, 2, 5 are 1/z1, z2/z1, z5/z1);
   inverse 0 or 1 = the two ways to enclose an inverse.  Then on the standard input
     REC pc0 pc1 rR0..5 rI0..5 {n (a b v)*n} * 12      the certified solution: middle, radii, twelve polynomials        -> RECOK
     CELL o0 o1 h0 h1 k0 k1 k2 t h                     offset and half widths of the box, three scales, t +- h (2^-80)  -> OK (operation, re, im, units of the middle, radius re, im)*m
   Compile:  gcc -O2 -o hulls hulls.c -lgmp */
#include <stdio.h>
#include <gmp.h>
#include <stdlib.h>
#include <string.h>

#define DMAX 4 /* largest degree of the forms */
#define NMMAX ((DMAX + 1) * (DMAX + 2) * (DMAX + 3) / 6) /* nmon(DMAX) */
#define NS 6
#define LINEMAX (1 << 24)

static const int WEIGHTS[13][2] = {{2, 3},     {3, 5},     {9, 13},    {19, 25},   {22, 36},   {41, 57},  {51, 71},
                                   {78, 100},  {92, 118},  {114, 162}, {166, 196}, {221, 255}, {221, 261}};
static int KD, KS, KW, KW2, KW3, NM;
static int MON[NMMAX][3], DEG[NMMAX];
static int NPAIR, PST[NMMAX + 1], PA[NMMAX * NMMAX], PB[NMMAX * NMMAX];
static int AXK[3];
static int NSTEPS;
static int EXACT, TURNED, CHART, SECOND;
static mpz_t G1;     /* 2^(w-1) */
static mpz_t TWOS;   /* 2^S */
static mpz_t TWO3S;  /* 2^(3S) */
static mpz_t SC80;   /* 2^80 */
static int UNSURE;
static char UNSURE_WHY[200];
static void unsure(const char *why) {
  if (!UNSURE) {
    UNSURE = 1;
    snprintf(UNSURE_WHY, sizeof UNSURE_WHY, "%s", why);
  }
}
static void die(const char *m) {
  fprintf(stderr, "hulls: %s\n", m);
  exit(2);
}

typedef struct {
  mpz_t c[NMMAX];
  mpz_t e;
  mpz_t bd;
} PM;
typedef struct {
  PM re, im;
} CT;
typedef struct {
  CT c;
  int alen;
  unsigned char pres[NS];
  CT a[NS];
  mpz_t r;
} AFF;

/* ---------------------------------------------------------------- init / copy */
static void pm_init(PM *x) {
  for (int k = 0; k < NMMAX; k++) mpz_init(x->c[k]);
  mpz_init(x->e);
  mpz_init(x->bd);
}
static void pm_clear(PM *x) {
  for (int k = 0; k < NMMAX; k++) mpz_clear(x->c[k]);
  mpz_clear(x->e);
  mpz_clear(x->bd);
}
static void ct_init(CT *x) {
  pm_init(&x->re);
  pm_init(&x->im);
}
static void ct_clear(CT *x) {
  pm_clear(&x->re);
  pm_clear(&x->im);
}
static void aff_init(AFF *x) {
  ct_init(&x->c);
  for (int j = 0; j < NS; j++) ct_init(&x->a[j]);
  mpz_init(x->r);
  x->alen = 0;
  memset(x->pres, 0, NS);
}
static void aff_clear(AFF *x) {
  ct_clear(&x->c);
  for (int j = 0; j < NS; j++) ct_clear(&x->a[j]);
  mpz_clear(x->r);
}
static void pm_set(PM *z, const PM *x) {
  if (z == x) return;
  for (int k = 0; k < NM; k++) mpz_set(z->c[k], x->c[k]);
  mpz_set(z->e, x->e);
  mpz_set(z->bd, x->bd);
}
static void ct_set(CT *z, const CT *x) {
  pm_set(&z->re, &x->re);
  pm_set(&z->im, &x->im);
}
static void aff_set(AFF *z, const AFF *x) {
  if (z == x) return;
  ct_set(&z->c, &x->c);
  z->alen = x->alen;
  memset(z->pres, 0, NS);
  for (int j = 0; j < x->alen; j++) {
    z->pres[j] = x->pres[j];
    if (x->pres[j]) ct_set(&z->a[j], &x->a[j]);
  }
  mpz_set(z->r, x->r);
}
static void pm_zero(PM *z) {
  for (int k = 0; k < NM; k++) mpz_set_ui(z->c[k], 0);
  mpz_set_ui(z->e, 0);
  mpz_set_ui(z->bd, 0);
}
static void ct_zero(CT *z) {
  pm_zero(&z->re);
  pm_zero(&z->im);
}
/* pfail e = PM 0 e 0 ; E must not be a coefficient of z */
static void pm_fail(PM *z, const mpz_t E) {
  for (int k = 0; k < NM; k++) mpz_set_ui(z->c[k], 0);
  mpz_set(z->e, E);
  mpz_set_ui(z->bd, 0);
}

/* ---------------------------------------------------------------- kit */
static int pexp_t(const int *t) { return t[0] + KW2 * t[1] + KW3 * t[2]; }
static int mon_index(int t0, int t1, int t2) {
  for (int k = 0; k < NM; k++)
    if (MON[k][0] == t0 && MON[k][1] == t1 && MON[k][2] == t2) return k;
  return -1;
}
static void kit_init(int D, int S, int W) {
  if (D < 1 || D > DMAX) die("kit degree out of range (1..DMAX of this build)");
  if (S <= 80) die("kit scale S must exceed 80 (hull_data2 / dnS / upS branch)");
  if (W < 2) die("kit width");
  KD = D;
  KS = S;
  KW = W;
  KW2 = WEIGHTS[D][0];
  KW3 = WEIGHTS[D][1];
  NM = 0;
  for (int d = 0; d <= D; d++)
    for (int i = 0; i <= d; i++)
      for (int j = 0; j <= i; j++) {
        MON[NM][0] = d - i;
        MON[NM][1] = i - j;
        MON[NM][2] = j;
        DEG[NM] = d;
        NM++;
      }
  if (NM != (D + 1) * (D + 2) * (D + 3) / 6) die("nmon");
  /* layout_ok: kept positions distinct; no degree D+1..2D monomial on a kept position */
  int pos[NMMAX];
  for (int k = 0; k < NM; k++) {
    pos[k] = pexp_t(MON[k]);
    for (int l = 0; l < k; l++)
      if (pos[l] == pos[k]) die("layout: kept positions collide");
  }
  for (int d = D + 1; d <= 2 * D; d++)
    for (int i = 0; i <= d; i++)
      for (int j = 0; j <= i; j++) {
        int u[3] = {d - i, i - j, j};
        int pu = pexp_t(u);
        for (int k = 0; k < NM; k++)
          if (pos[k] == pu) die("layout: high-degree monomial on a kept position");
      }
  /* products grouped by output monomial */
  NPAIR = 0;
  for (int u = 0; u < NM; u++) {
    PST[u] = NPAIR;
    for (int k1 = 0; k1 < NM; k1++)
      for (int k2 = 0; k2 < NM; k2++) {
        if (DEG[k1] + DEG[k2] > D) continue;
        if (MON[k1][0] + MON[k2][0] == MON[u][0] && MON[k1][1] + MON[k2][1] == MON[u][1] &&
            MON[k1][2] + MON[k2][2] == MON[u][2]) {
          PA[NPAIR] = k1;
          PB[NPAIR] = k2;
          NPAIR++;
        }
      }
  }
  PST[NM] = NPAIR;
  AXK[0] = mon_index(1, 0, 0);
  AXK[1] = mon_index(0, 1, 0);
  AXK[2] = mon_index(0, 0, 1);
  NSTEPS = D <= 1 ? 2 : D <= 3 ? 3 : D <= 7 ? 4 : D <= 15 ? 5 : 6;
  mpz_init(G1);
  mpz_ui_pow_ui(G1, 2, (unsigned long)(W - 1));
  mpz_init(TWOS);
  mpz_ui_pow_ui(TWOS, 2, (unsigned long)S);
  mpz_init(TWO3S);
  mpz_ui_pow_ui(TWO3S, 2, (unsigned long)(3 * S));
  mpz_init(SC80);
  mpz_ui_pow_ui(SC80, 2, 80);
}

/* ---------------------------------------------------------------- norms */
static void l1_add(mpz_t out, const PM *x) { /* out += sum |c_k| */
  for (int k = 0; k < NM; k++) {
    if (mpz_sgn(x->c[k]) >= 0)
      mpz_add(out, out, x->c[k]);
    else
      mpz_sub(out, out, x->c[k]);
  }
}
static void mag1_add(mpz_t out, const PM *x) { /* out += n1 x + x.e */
  l1_add(out, x);
  mpz_add(out, out, x->e);
}
static void mag1(mpz_t out, const PM *x) {
  mpz_set_ui(out, 0);
  mag1_add(out, x);
}
static void magC(mpz_t out, const CT *x) {
  mpz_set_ui(out, 0);
  mag1_add(out, &x->re);
  mag1_add(out, &x->im);
}
static int digit_ok(const mpz_t c) { return mpz_sgn(c) == 0 || mpz_sizeinbase(c, 2) < (size_t)KW; } /* |c| < 2^(w-1) */

/* mkTM v e = PM v e (absdV v % digit1) ; checks the digit range the packed identity needs */
static void mktm(PM *z, mpz_t *v, const mpz_t e) {
  for (int k = 0; k < NM; k++) {
    if (!digit_ok(v[k])) unsure("mkTM digit >= 2^(w-1)");
    mpz_set(z->c[k], v[k]);
  }
  mpz_set(z->e, e);
  mpz_set_ui(z->bd, 0);
  l1_add(z->bd, z);
  if (mpz_cmp(z->bd, G1) >= 0) unsure("mkTM L1 >= 2^(w-1)");
}

/* ---------------------------------------------------------------- PM ops */
static mpz_t PQ_t, PQ_m;
static void padd(PM *z, const PM *x, const PM *y) {
  mpz_add(PQ_t, x->bd, y->bd);
  int ok = mpz_cmp(PQ_t, G1) < 0;
  if (ok) {
    for (int k = 0; k < NM; k++) mpz_add(z->c[k], x->c[k], y->c[k]);
    mpz_add(z->e, x->e, y->e);
    mpz_set(z->bd, PQ_t);
  } else {
    mag1(PQ_m, x);
    mag1_add(PQ_m, y);
    pm_fail(z, PQ_m);
  }
}
static void psub(PM *z, const PM *x, const PM *y) { /* padd x (pneg y) */
  mpz_add(PQ_t, x->bd, y->bd);
  int ok = mpz_cmp(PQ_t, G1) < 0;
  if (ok) {
    for (int k = 0; k < NM; k++) mpz_sub(z->c[k], x->c[k], y->c[k]);
    mpz_add(z->e, x->e, y->e);
    mpz_set(z->bd, PQ_t);
  } else {
    mag1(PQ_m, x);
    mag1_add(PQ_m, y);
    pm_fail(z, PQ_m);
  }
}
static void pneg(PM *z, const PM *x) {
  for (int k = 0; k < NM; k++) mpz_neg(z->c[k], x->c[k]);
  mpz_set(z->e, x->e);
  mpz_set(z->bd, x->bd);
}
static mpz_t PS_a, PS_t, PS_m;
static void pscale(PM *z, const mpz_t v, const PM *x) {
  mpz_abs(PS_a, v);
  mpz_mul(PS_t, x->bd, PS_a);
  int ok = mpz_cmp(PS_t, G1) < 0;
  if (ok) {
    for (int k = 0; k < NM; k++) mpz_mul(z->c[k], x->c[k], v);
    mpz_mul(z->e, x->e, PS_a);
    mpz_set(z->bd, PS_t);
  } else {
    mag1(PS_m, x);
    mpz_mul(PS_m, PS_m, PS_a);
    pm_fail(z, PS_m);
  }
}
static mpz_t PC_a;
static void pconst(PM *z, const mpz_t v) {
  mpz_abs(PC_a, v);
  int ok = mpz_cmp(PC_a, G1) < 0;
  if (ok) {
    mpz_set(z->c[0], v);
    for (int k = 1; k < NM; k++) mpz_set_ui(z->c[k], 0);
    mpz_set_ui(z->e, 0);
    mpz_set(z->bd, PC_a);
  } else {
    pm_fail(z, PC_a);
  }
}
static mpz_t PL_s, PL_c, PL_h;
static void plin(PM *z, const mpz_t c, const mpz_t h, int i) {
  mpz_abs(PL_c, c);
  mpz_abs(PL_h, h);
  mpz_add(PL_s, PL_c, PL_h);
  int ok = mpz_cmp(PL_s, G1) < 0;
  if (ok) {
    for (int k = 0; k < NM; k++) mpz_set_ui(z->c[k], 0);
    mpz_set(z->c[0], c);
    mpz_set(z->c[AXK[(i == 0) ? 0 : (i == 1) ? 1 : 2]], h);
    mpz_set_ui(z->e, 0);
    mpz_set(z->bd, PL_s);
  } else {
    pm_fail(z, PL_s);
  }
}
static mpz_t PD_q;
/* the constant k / 2^e: exact for e <= S, else rounded down with error 1 */
static void pcstD(PM *z, const mpz_t k, long e) {
  if (e <= KS) {
    mpz_mul_2exp(PD_q, k, (unsigned long)(KS - e));
    pconst(z, PD_q);
  } else {
    mpz_mul_2exp(PD_q, k, (unsigned long)KS);
    mpz_fdiv_q_2exp(PD_q, PD_q, (unsigned long)e);
    pconst(z, PD_q);
    mpz_add_ui(z->e, z->e, 1);
  }
}

/* ---------------------------------------------------------------- CT ops */
static void cadd(CT *z, const CT *x, const CT *y) {
  padd(&z->re, &x->re, &y->re);
  padd(&z->im, &x->im, &y->im);
}
static void csub(CT *z, const CT *x, const CT *y) {
  psub(&z->re, &x->re, &y->re);
  psub(&z->im, &x->im, &y->im);
}
static void cneg(CT *z, const CT *x) {
  pneg(&z->re, &x->re);
  pneg(&z->im, &x->im);
}
static mpz_t CC_v;
static void ccst_si(CT *z, long kr, long ki) { /* (pconst (kr 2^S), pconst (ki 2^S)) */
  mpz_set_si(CC_v, kr);
  mpz_mul_2exp(CC_v, CC_v, (unsigned long)KS);
  pconst(&z->re, CC_v);
  mpz_set_si(CC_v, ki);
  mpz_mul_2exp(CC_v, CC_v, (unsigned long)KS);
  pconst(&z->im, CC_v);
}
static void ccstD(CT *z, const mpz_t kr, const mpz_t ki, long e) {
  pcstD(&z->re, kr, e);
  pcstD(&z->im, ki, e);
}
static void ccstD_si(CT *z, long kr, long ki, long e) {
  mpz_t a, b;
  mpz_init_set_si(a, kr);
  mpz_init_set_si(b, ki);
  ccstD(z, a, b, e);
  mpz_clear(a);
  mpz_clear(b);
}
static void caddErr(CT *z, const mpz_t er, const mpz_t ei) {
  mpz_add(z->re.e, z->re.e, er);
  mpz_add(z->im.e, z->im.e, ei);
}
static PM CK_p1, CK_p2, CK_p3, CK_p4;
static void ckmul(CT *z, const CT *x, const mpz_t kr, const mpz_t ki) {
  if (mpz_sgn(ki) == 0) {
    pscale(&z->re, kr, &x->re);
    pscale(&z->im, kr, &x->im);
  } else if (mpz_sgn(kr) == 0) {
    pscale(&CK_p1, ki, &x->im);
    pscale(&CK_p2, ki, &x->re);
    pneg(&z->re, &CK_p1);
    pm_set(&z->im, &CK_p2);
  } else {
    pscale(&CK_p1, kr, &x->re);
    pscale(&CK_p2, ki, &x->im);
    pscale(&CK_p3, kr, &x->im);
    pscale(&CK_p4, ki, &x->re);
    psub(&z->re, &CK_p1, &CK_p2);
    padd(&z->im, &CK_p3, &CK_p4);
  }
}

/* ---------------------------------------------------------------- multiplication (cmulC / cmulS) */
static mpz_t CM_s[NMMAX], CM_k1[NMMAX], CM_k2[NMMAX], CM_k3[NMMAX], CM_re[NMMAX], CM_im[NMMAX], CM_acc;
static mpz_t CM_L[4][DMAX + 2], CM_T[4][DMAX + 2], CM_t, CM_h, CM_ere, CM_eim, CM_x;

static void tmul_keep(mpz_t *out, mpz_t *A, mpz_t *B) { /* keep(A.v * B.v) per kept monomial */
  for (int u = 0; u < NM; u++) {
    mpz_set_ui(CM_acc, 0);
    for (int p = PST[u]; p < PST[u + 1]; p++) mpz_addmul(CM_acc, A[PA[p]], B[PB[p]]);
    mpz_fdiv_q_2exp(out[u], CM_acc, (unsigned long)KS);
  }
}
static void ldeg(mpz_t *L, mpz_t *T, const PM *x) { /* L[d] = L1 of degree d, T[m] = L1 of degree >= m */
  for (int d = 0; d <= KD + 1; d++) mpz_set_ui(L[d], 0);
  for (int k = 0; k < NM; k++) {
    if (mpz_sgn(x->c[k]) >= 0)
      mpz_add(L[DEG[k]], L[DEG[k]], x->c[k]);
    else
      mpz_sub(L[DEG[k]], L[DEG[k]], x->c[k]);
  }
  mpz_set_ui(T[KD + 1], 0);
  for (int m = KD; m >= 0; m--) mpz_add(T[m], T[m + 1], L[m]);
}
static void hiB_add(mpz_t out, mpz_t *Lx, mpz_t *Ty) { /* out += sum_{i<D} nDeg(x, i+1) nTail(y, D-i) */
  for (int i = 0; i < KD; i++) mpz_addmul(out, Lx[i + 1], Ty[KD - i]);
}
static void cmul_core(CT *z, const CT *x, const CT *y, int witherr) {
  const PM *a = &x->re, *b = &x->im, *c = &y->re, *d = &y->im;
  mpz_add(CM_t, a->bd, b->bd);
  mpz_add(CM_h, c->bd, d->bd);
  mpz_mul(CM_t, CM_t, CM_h);
  mpz_mul_2exp(CM_t, CM_t, 1);
  int ok = mpz_cmp(CM_t, G1) < 0;
  if (ok) {
    for (int k = 0; k < NM; k++) mpz_add(CM_s[k], a->c[k], b->c[k]);
    tmul_keep(CM_k1, (mpz_t *)c->c, CM_s); /* keep (c.v * (a.v + b.v)) */
    for (int k = 0; k < NM; k++) mpz_add(CM_s[k], c->c[k], d->c[k]);
    tmul_keep(CM_k2, (mpz_t *)b->c, CM_s); /* keep (b.v * (c.v + d.v)) */
    for (int k = 0; k < NM; k++) mpz_sub(CM_s[k], d->c[k], c->c[k]);
    tmul_keep(CM_k3, (mpz_t *)a->c, CM_s); /* keep (a.v * (d.v - c.v)) */
    if (witherr) {
      ldeg(CM_L[0], CM_T[0], a);
      ldeg(CM_L[1], CM_T[1], b);
      ldeg(CM_L[2], CM_T[2], c);
      ldeg(CM_L[3], CM_T[3], d);
      /* n1 = T[.][0] ; ere = ceilS(na c.e + nc a.e + nb d.e + nd b.e + a.e c.e + b.e d.e + hiB a c + hiB b d) + 2 nmon */
      mpz_mul(CM_ere, CM_T[0][0], c->e);
      mpz_addmul(CM_ere, CM_T[2][0], a->e);
      mpz_addmul(CM_ere, CM_T[1][0], d->e);
      mpz_addmul(CM_ere, CM_T[3][0], b->e);
      mpz_addmul(CM_ere, a->e, c->e);
      mpz_addmul(CM_ere, b->e, d->e);
      hiB_add(CM_ere, CM_L[0], CM_T[2]);
      hiB_add(CM_ere, CM_L[1], CM_T[3]);
      mpz_cdiv_q_2exp(CM_ere, CM_ere, (unsigned long)KS);
      mpz_add_ui(CM_ere, CM_ere, (unsigned long)(2 * NM));
      /* eim = ceilS(na d.e + nd a.e + nb c.e + nc b.e + a.e d.e + b.e c.e + hiB a d + hiB b c) + 2 nmon */
      mpz_mul(CM_eim, CM_T[0][0], d->e);
      mpz_addmul(CM_eim, CM_T[3][0], a->e);
      mpz_addmul(CM_eim, CM_T[1][0], c->e);
      mpz_addmul(CM_eim, CM_T[2][0], b->e);
      mpz_addmul(CM_eim, a->e, d->e);
      mpz_addmul(CM_eim, b->e, c->e);
      hiB_add(CM_eim, CM_L[0], CM_T[3]);
      hiB_add(CM_eim, CM_L[1], CM_T[2]);
      mpz_cdiv_q_2exp(CM_eim, CM_eim, (unsigned long)KS);
      mpz_add_ui(CM_eim, CM_eim, (unsigned long)(2 * NM));
    } else {
      mpz_set_ui(CM_ere, 0);
      mpz_set_ui(CM_eim, 0);
    }
    for (int k = 0; k < NM; k++) {
      mpz_sub(CM_re[k], CM_k1[k], CM_k2[k]);
      mpz_add(CM_im[k], CM_k1[k], CM_k3[k]);
    }
    mktm(&z->re, CM_re, CM_ere);
    mktm(&z->im, CM_im, CM_eim);
  } else {
    if (witherr) {
      mag1(CM_ere, a);
      mag1_add(CM_ere, b);
      mag1(CM_x, c);
      mag1_add(CM_x, d);
      mpz_mul(CM_ere, CM_ere, CM_x);
      mpz_cdiv_q_2exp(CM_ere, CM_ere, (unsigned long)KS);
    } else {
      mpz_set_ui(CM_ere, 0);
    }
    pm_fail(&z->re, CM_ere);
    pm_fail(&z->im, CM_ere);
  }
}
static void cmulC(CT *z, const CT *x, const CT *y) { cmul_core(z, x, y, 1); }
static void cmulS(CT *z, const CT *x, const CT *y) { cmul_core(z, x, y, 0); }

/* ---------------------------------------------------------------- reciprocal and square root */
static void nsub_z(mpz_t z, const mpz_t a, const mpz_t b) { /* Nat truncating subtraction */
  if (mpz_cmp(a, b) >= 0)
    mpz_sub(z, a, b);
  else
    mpz_set_ui(z, 0);
}
static void ceilDivN(mpz_t z, const mpz_t n, const mpz_t d) { /* ndiv(n + nsub(d, 1), d), 0 when d = 0 ; n >= 0 */
  if (mpz_sgn(d) <= 0) {
    mpz_set_ui(z, 0);
    return;
  }
  mpz_cdiv_q(z, n, d);
}
static long nbits(const mpz_t n) { return mpz_sgn(n) == 0 ? 0 : (long)mpz_sizeinbase(n, 2); }
static void isqrt_m9(mpz_t r, const mpz_t n) { /* whole square root: Newton from 2^ceil(bits/2), at most 128 rounds */
  if (mpz_sgn(n) == 0) {
    mpz_set_ui(r, 0);
    return;
  }
  mpz_t x, y;
  mpz_init(x);
  mpz_init(y);
  mpz_set_ui(x, 1);
  mpz_mul_2exp(x, x, (unsigned long)((nbits(n) + 1) >> 1));
  int done = 0;
  for (int it = 0; it < 128; it++) {
    mpz_fdiv_q(y, n, x);
    mpz_add(y, y, x);
    mpz_fdiv_q_2exp(y, y, 1);
    if (mpz_cmp(x, y) <= 0) {
      done = 1;
      break;
    }
    mpz_set(x, y);
  }
  (void)done;
  mpz_set(r, x);
  mpz_clear(x);
  mpz_clear(y);
}
static void recipSeed(CT *z, const CT *w) {
  mpz_t a, b, den, t, q;
  mpz_init_set(a, w->re.c[0]);
  mpz_init_set(b, w->im.c[0]);
  mpz_init(den);
  mpz_init(t);
  mpz_init(q);
  mpz_mul(den, a, a);
  mpz_addmul(den, b, b);
  if (mpz_sgn(den) == 0) {
    ct_zero(z);
  } else {
    mpz_abs(t, a);
    mpz_mul_2exp(t, t, (unsigned long)(2 * KS));
    mpz_fdiv_q(q, t, den);
    if (mpz_sgn(a) < 0) mpz_neg(q, q);
    pconst(&z->re, q);
    mpz_abs(t, b);
    mpz_mul_2exp(t, t, (unsigned long)(2 * KS));
    mpz_fdiv_q(q, t, den);
    if (!(mpz_sgn(b) < 0)) mpz_neg(q, q);
    pconst(&z->im, q);
  }
  mpz_clear(a);
  mpz_clear(b);
  mpz_clear(den);
  mpz_clear(t);
  mpz_clear(q);
}
static void recipIter(CT *y, const CT *w, int n) { /* y <- y (2 - w y), n times (cmulS) */
  CT t1, two;
  ct_init(&t1);
  ct_init(&two);
  ccst_si(&two, 2, 0);
  for (int i = 0; i < n; i++) {
    cmulS(&t1, w, y);
    csub(&t1, &two, &t1);
    cmulS(y, y, &t1);
  }
  ct_clear(&t1);
  ct_clear(&two);
}
static long cbits(const CT *w) {
  mpz_t a, b;
  mpz_init(a);
  mpz_init(b);
  mpz_abs(a, w->re.c[0]);
  mpz_abs(b, w->im.c[0]);
  long r = (mpz_cmp(a, b) <= 0) ? nbits(b) : nbits(a);
  mpz_clear(a);
  mpz_clear(b);
  return r;
}
static long lnsub(long a, long b) { return a >= b ? a - b : 0; }
static void recipY(CT *y, const CT *w) {
  long k = lnsub(lnsub(KS, 1), cbits(w));
  if (k == 0) {
    recipSeed(y, w);
    recipIter(y, w, NSTEPS);
    return;
  }
  CT wp;
  ct_init(&wp);
  mpz_t p2, zero;
  mpz_init(p2);
  mpz_init(zero);
  mpz_ui_pow_ui(p2, 2, (unsigned long)k);
  ckmul(&wp, w, p2, zero);
  recipSeed(y, &wp);
  recipIter(y, &wp, NSTEPS);
  ckmul(y, y, p2, zero);
  ct_clear(&wp);
  mpz_clear(p2);
  mpz_clear(zero);
}
/* returns recipOK ; out = crecip w */
static int crecip_ok(CT *out, const CT *w) {
  CT y, dd, one;
  ct_init(&y);
  ct_init(&dd);
  ct_init(&one);
  recipY(&y, w);
  ccst_si(&one, 1, 0);
  cmulC(&dd, w, &y);
  csub(&dd, &one, &dd); /* recipD */
  mpz_t dl, my, n, den, E;
  mpz_init(dl);
  mpz_init(my);
  mpz_init(n);
  mpz_init(den);
  mpz_init(E);
  magC(dl, &dd);
  int ok = mpz_cmp(dl, TWOS) < 0;
  magC(my, &y);
  mpz_mul(n, my, dl);
  nsub_z(den, TWOS, dl);
  ceilDivN(E, n, den);
  ct_set(out, &y);
  caddErr(out, E, E);
  mpz_clear(dl);
  mpz_clear(my);
  mpz_clear(n);
  mpz_clear(den);
  mpz_clear(E);
  ct_clear(&y);
  ct_clear(&dd);
  ct_clear(&one);
  return ok;
}
static void sqrtSeed(CT *z, const CT *w) {
  mpz_t a, b, A, B, N, s, re_arg, im_arg, q;
  mpz_init_set(a, w->re.c[0]);
  mpz_init_set(b, w->im.c[0]);
  mpz_init(A);
  mpz_init(B);
  mpz_init(N);
  mpz_init(s);
  mpz_init(re_arg);
  mpz_init(im_arg);
  mpz_init(q);
  mpz_abs(A, a);
  mpz_mul_2exp(A, A, (unsigned long)KS);
  mpz_abs(B, b);
  mpz_mul_2exp(B, B, (unsigned long)KS);
  mpz_mul(s, A, A);
  mpz_addmul(s, B, B);
  isqrt_m9(N, s);
  if (mpz_sgn(a) < 0) {
    nsub_z(re_arg, N, A);
    mpz_add(im_arg, N, A);
  } else {
    mpz_add(re_arg, N, A);
    nsub_z(im_arg, N, A);
  }
  mpz_fdiv_q_2exp(s, re_arg, 1);
  isqrt_m9(q, s);
  pconst(&z->re, q);
  mpz_fdiv_q_2exp(s, im_arg, 1);
  isqrt_m9(q, s);
  if (mpz_sgn(b) < 0) mpz_neg(q, q);
  pconst(&z->im, q);
  mpz_clear(a);
  mpz_clear(b);
  mpz_clear(A);
  mpz_clear(B);
  mpz_clear(N);
  mpz_clear(s);
  mpz_clear(re_arg);
  mpz_clear(im_arg);
  mpz_clear(q);
}
static void rsqrtIter(CT *r, const CT *zh, int n) { /* r <- r (3/2 - zh r r), n times (cmulS) */
  CT t1, c32;
  ct_init(&t1);
  ct_init(&c32);
  ccstD_si(&c32, 3, 0, 1);
  for (int i = 0; i < n; i++) {
    cmulS(&t1, r, r);
    cmulS(&t1, zh, &t1);
    csub(&t1, &c32, &t1);
    cmulS(r, r, &t1);
  }
  ct_clear(&t1);
  ct_clear(&c32);
}
static void sqrtY0(CT *y, const CT *w) {
  CT zh, half, seed, r;
  ct_init(&zh);
  ct_init(&half);
  ct_init(&seed);
  ct_init(&r);
  ccstD_si(&half, 1, 0, 1);
  cmulS(&zh, w, &half);
  sqrtSeed(&seed, w);
  recipSeed(&r, &seed);
  rsqrtIter(&r, &zh, NSTEPS);
  cmulS(y, w, &r);
  ct_clear(&zh);
  ct_clear(&half);
  ct_clear(&seed);
  ct_clear(&r);
}
static void sqrtY(CT *y, const CT *w) {
  long k = lnsub(lnsub(KS, 2), cbits(w)) >> 1;
  if (k == 0) {
    sqrtY0(y, w);
    return;
  }
  CT wp, y0, sc;
  ct_init(&wp);
  ct_init(&y0);
  ct_init(&sc);
  mpz_t p2, zero;
  mpz_init(p2);
  mpz_init(zero);
  mpz_ui_pow_ui(p2, 2, (unsigned long)(2 * k));
  ckmul(&wp, w, p2, zero);
  sqrtY0(&y0, &wp);
  ccstD_si(&sc, 1, 0, k);
  cmulS(y, &y0, &sc);
  ct_clear(&wp);
  ct_clear(&y0);
  ct_clear(&sc);
  mpz_clear(p2);
  mpz_clear(zero);
}
/* returns sqrtOK w ; out = csqrt w */
static int csqrt_ok(CT *out, const CT *w) {
  CT y, dd;
  ct_init(&y);
  ct_init(&dd);
  sqrtY(&y, w);
  mpz_t n1y, m, c2, num, den, E;
  mpz_init(n1y);
  mpz_init(m);
  mpz_init(c2);
  mpz_init(num);
  mpz_init(den);
  mpz_init(E);
  mag1(n1y, &y.re);                /* n1 y0 + y0.e */
  mpz_mul_2exp(c2, y.re.c[0], 1);  /* 2 c0 y0 */
  int ok = mpz_cmp(n1y, c2) < 0;   /* posT */
  mpz_sub(m, c2, n1y);             /* sqrtM */
  cmulC(&dd, &y, &y);
  csub(&dd, w, &dd); /* sqrtD */
  magC(num, &dd);
  mpz_mul_2exp(num, num, (unsigned long)KS);
  if (mpz_sgn(m) > 0)
    mpz_set(den, m);
  else
    mpz_set_ui(den, 0);
  ceilDivN(E, num, den);
  ct_set(out, &y);
  caddErr(out, E, E);
  mpz_clear(n1y);
  mpz_clear(m);
  mpz_clear(c2);
  mpz_clear(num);
  mpz_clear(den);
  mpz_clear(E);
  ct_clear(&y);
  ct_clear(&dd);
  return ok;
}

/* ---------------------------------------------------------------- affine forms in six complex unknowns of a known size */
static mpz_t RS[NS];
static mpz_t AF_t, AF_u, AF_v, AF_w;

static void mH(mpz_t out, const AFF *x) { /* sum over the common prefix of a and rs of magO(a_j) rs_j */
  mpz_set_ui(out, 0);
  int n = x->alen < NS ? x->alen : NS;
  for (int j = 0; j < n; j++) {
    if (!x->pres[j]) continue;
    magC(AF_w, &x->a[j]);
    mpz_addmul(out, AF_w, RS[j]);
  }
}
static void sB(mpz_t out, const AFF *x) {
  mH(out, x);
  mpz_mul_2exp(out, out, 1);
  mpz_add(out, out, x->r);
}
static void collapse(CT *out, const AFF *x) {
  mpz_t E;
  mpz_init(E);
  mH(E, x);
  mpz_add(E, E, x->r);
  mpz_cdiv_q_2exp(E, E, (unsigned long)KS);
  ct_set(out, &x->c);
  caddErr(out, E, E);
  mpz_clear(E);
}
static void plain(AFF *z) {
  z->alen = 0;
  memset(z->pres, 0, NS);
  mpz_set_ui(z->r, 0);
}
static void a_add(AFF *z, const AFF *x, const AFF *y) {
  cadd(&z->c, &x->c, &y->c);
  int n = x->alen > y->alen ? x->alen : y->alen;
  for (int j = 0; j < n; j++) {
    int px = j < x->alen && x->pres[j], py = j < y->alen && y->pres[j];
    if (!px && !py)
      z->pres[j] = 0;
    else if (!px) {
      z->pres[j] = 1;
      ct_set(&z->a[j], &y->a[j]);
    } else if (!py) {
      z->pres[j] = 1;
      ct_set(&z->a[j], &x->a[j]);
    } else {
      z->pres[j] = 1;
      cadd(&z->a[j], &x->a[j], &y->a[j]);
    }
  }
  for (int j = n; j < NS; j++) z->pres[j] = 0;
  z->alen = n;
  mpz_add(z->r, x->r, y->r);
}
static void a_sub(AFF *z, const AFF *x, const AFF *y) {
  csub(&z->c, &x->c, &y->c);
  int n = x->alen > y->alen ? x->alen : y->alen;
  for (int j = 0; j < n; j++) {
    int px = j < x->alen && x->pres[j], py = j < y->alen && y->pres[j];
    if (!px && !py)
      z->pres[j] = 0;
    else if (!py) {
      z->pres[j] = 1;
      ct_set(&z->a[j], &x->a[j]);
    } else if (!px) {
      z->pres[j] = 1;
      cneg(&z->a[j], &y->a[j]);
    } else {
      z->pres[j] = 1;
      csub(&z->a[j], &x->a[j], &y->a[j]);
    }
  }
  for (int j = n; j < NS; j++) z->pres[j] = 0;
  z->alen = n;
  mpz_add(z->r, x->r, y->r);
}
static void a_neg(AFF *z, const AFF *x) {
  cneg(&z->c, &x->c);
  z->alen = x->alen;
  for (int j = 0; j < NS; j++) {
    z->pres[j] = (j < x->alen) ? x->pres[j] : 0;
    if (z->pres[j]) cneg(&z->a[j], &x->a[j]);
  }
  mpz_set(z->r, x->r);
}
static void a_kmul(AFF *z, const AFF *x, const mpz_t kr, const mpz_t ki) {
  ckmul(&z->c, &x->c, kr, ki);
  z->alen = x->alen;
  for (int j = 0; j < NS; j++) {
    z->pres[j] = (j < x->alen) ? x->pres[j] : 0;
    if (z->pres[j]) ckmul(&z->a[j], &x->a[j], kr, ki);
  }
  mpz_abs(AF_t, kr);
  mpz_abs(AF_u, ki);
  mpz_add(AF_t, AF_t, AF_u);
  mpz_mul(z->r, x->r, AF_t);
}
static CT AM_t1, AM_t2;
static void a_mul(AFF *z, const AFF *x, const AFF *y) { /* z must not alias x or y */
  const CT *cx = &x->c, *cy = &y->c;
  /* r = ceilDiv(sB x sB y + 2^S (magC cx y.r + magC cy x.r), 2^(2S)) */
  sB(AF_t, x);
  sB(AF_u, y);
  mpz_mul(AF_t, AF_t, AF_u);
  magC(AF_u, cx);
  mpz_mul(AF_u, AF_u, y->r);
  magC(AF_v, cy);
  mpz_addmul(AF_u, AF_v, x->r);
  mpz_mul_2exp(AF_u, AF_u, (unsigned long)KS);
  mpz_add(AF_t, AF_t, AF_u);
  mpz_cdiv_q_2exp(z->r, AF_t, (unsigned long)(2 * KS));
  int n = x->alen > y->alen ? x->alen : y->alen;
  for (int j = 0; j < n; j++) {
    int px = j < x->alen && x->pres[j], py = j < y->alen && y->pres[j];
    if (!px && !py)
      z->pres[j] = 0;
    else if (!py) {
      z->pres[j] = 1;
      cmulC(&z->a[j], &x->a[j], cy);
    } else if (!px) {
      z->pres[j] = 1;
      cmulC(&z->a[j], cx, &y->a[j]);
    } else {
      z->pres[j] = 1;
      cmulC(&AM_t1, cx, &y->a[j]);
      cmulC(&AM_t2, &x->a[j], cy);
      cadd(&z->a[j], &AM_t1, &AM_t2);
    }
  }
  for (int j = n; j < NS; j++) z->pres[j] = 0;
  z->alen = n;
  cmulC(&z->c, cx, cy);
}
/* inv x with flag ; z must not alias x */
static int a_inv(AFF *z, const AFF *x) {
  CT y, y2, t;
  ct_init(&y);
  ct_init(&y2);
  ct_init(&t);
  int rok = crecip_ok(&y, &x->c);
  mpz_t s, my, my2, a1, a2, d2;
  mpz_init(s);
  mpz_init(my);
  mpz_init(my2);
  mpz_init(a1);
  mpz_init(a2);
  mpz_init(d2);
  sB(s, x);
  magC(my, &y);
  /* invOK: recipOK && sB x * magC(crecip c) < 2^(3S) */
  mpz_mul(a1, s, my);
  int ok = rok && (mpz_cmp(a1, TWO3S) < 0);
  if (!SECOND) cmulC(&y2, &y, &y);
  z->alen = x->alen;
  for (int j = 0; j < NS; j++) {
    z->pres[j] = (j < x->alen) ? x->pres[j] : 0;
    if (z->pres[j]) {
      if (SECOND) { /* (a y) y in place of a (y y) */
        cmulC(&t, &x->a[j], &y);
        cmulC(&y2, &t, &y);
        cneg(&z->a[j], &y2);
      } else {
        cmulC(&t, &x->a[j], &y2);
        cneg(&z->a[j], &t);
      }
    }
  }
  if (SECOND) { /* with M = s - r: ceil(my 2^S (M my)^2 / (2^(3S) (2^(3S) - M my))) + ceil(r my^2 2^(4S) / ((2^(3S) - M my) (2^(3S) - s my))) */
    mpz_t M, AQ, n1, e1, e2;
    mpz_init(M);
    mpz_init(AQ);
    mpz_init(n1);
    mpz_init(e1);
    mpz_init(e2);
    mH(M, x);
    mpz_mul_2exp(M, M, 1);
    mpz_mul(AQ, M, my);
    nsub_z(e1, TWO3S, AQ);
    nsub_z(e2, TWO3S, a1); /* a1 = s my */
    mpz_mul(n1, my, AQ);
    mpz_mul(n1, n1, AQ);
    mpz_mul_2exp(n1, n1, (unsigned long)KS);
    mpz_mul(d2, TWO3S, e1);
    ceilDivN(a2, n1, d2);
    mpz_mul(n1, x->r, my);
    mpz_mul(n1, n1, my);
    mpz_mul_2exp(n1, n1, (unsigned long)(4 * KS));
    mpz_mul(d2, e1, e2);
    ceilDivN(a1, n1, d2);
    mpz_add(z->r, a2, a1);
    mpz_clear(M);
    mpz_clear(AQ);
    mpz_clear(n1);
    mpz_clear(e1);
    mpz_clear(e2);
  } else {
  magC(my2, &y2);
  /* r = ceil(r my2 / 2^S) + ceil(s s my2 my / (2^S (2^(3S) - s my))) */
  mpz_mul(a2, x->r, my2);
  mpz_cdiv_q_2exp(a2, a2, (unsigned long)KS);
  nsub_z(d2, TWO3S, a1); /* a1 = s my */
  mpz_mul_2exp(d2, d2, (unsigned long)KS);
  mpz_mul(a1, s, s);
  mpz_mul(a1, a1, my2);
  mpz_mul(a1, a1, my);
  ceilDivN(a1, a1, d2);
  mpz_add(z->r, a2, a1);
  }
  ct_set(&z->c, &y);
  mpz_clear(s);
  mpz_clear(my);
  mpz_clear(my2);
  mpz_clear(a1);
  mpz_clear(a2);
  mpz_clear(d2);
  ct_clear(&y);
  ct_clear(&y2);
  ct_clear(&t);
  return ok;
}
static void a_cnj(AFF *z, const AFF *x) {
  CT t;
  ct_init(&t);
  collapse(&t, x);
  pm_set(&z->c.re, &t.re);
  pneg(&z->c.im, &t.im);
  plain(z);
  ct_clear(&t);
}
static int a_sqrt(AFF *z, const AFF *x) {
  CT t;
  ct_init(&t);
  collapse(&t, x);
  int ok = csqrt_ok(&z->c, &t);
  plain(z);
  ct_clear(&t);
  return ok;
}

/* ---------------------------------------------------------------- programs */
typedef struct {
  char op;
  int x, y;
  mpz_t k1, k2; /* constants (c / d / k) */
  long e;       /* d: exponent ; p: power */
} INS;
static INS *PROG;
static int NPROG;
static int NSLOT, *SLOTREG;
static AFF *REGS, ENV[24], FRONT, HOLD;

static const AFF *tget(AFF *regs, int n, int i) {
  if (i < 0) die("negative register index");
  if (i < n) return &regs[i];
  if (n == 0) die("tget on empty register list");
  return &regs[n - 1];
}
/* MixHoTM.KEval.kvalues over affOps ; stops at the first failed flag (later registers are not read then) */
static int akvalues(AFF *regs, const AFF *env, int nenv, const INS *prog, int np, int *flag) {
  *flag = 1;
  for (int n = 0; n < np; n++) {
    const INS *I = &prog[n];
    AFF *z = &regs[n];
    switch (I->op) {
      case '-':
        break;
      case 'v':
        if (I->x >= 0 && I->x < nenv)
          aff_set(z, &env[I->x]);
        else {
          ct_zero(&z->c);
          plain(z);
        }
        break;
      case 'c':
        mpz_mul_2exp(AF_t, I->k1, (unsigned long)KS);
        pconst(&z->c.re, AF_t);
        mpz_mul_2exp(AF_t, I->k2, (unsigned long)KS);
        pconst(&z->c.im, AF_t);
        plain(z);
        break;
      case 'd':
        ccstD(&z->c, I->k1, I->k2, I->e);
        plain(z);
        break;
      case 'a':
        a_add(z, tget(regs, n, I->x), tget(regs, n, I->y));
        break;
      case 's':
        a_sub(z, tget(regs, n, I->x), tget(regs, n, I->y));
        break;
      case 'm':
        a_mul(z, tget(regs, n, I->x), tget(regs, n, I->y));
        break;
      case 'n':
        a_neg(z, tget(regs, n, I->x));
        break;
      case 'k':
        a_kmul(z, tget(regs, n, I->x), I->k1, I->k2);
        break;
      case 'p': {
        const AFF *A = tget(regs, n, I->x);
        long reps = I->e - 2 > 0 ? I->e - 2 : 0;
        AFF P, Q;
        aff_init(&P);
        aff_init(&Q);
        aff_set(&P, A);
        for (long t = 0; t < reps; t++) {
          a_mul(&Q, &P, A);
          aff_set(&P, &Q);
        }
        a_mul(z, &P, A);
        aff_clear(&P);
        aff_clear(&Q);
        break;
      }
      case 'i': {
        int ok = a_inv(z, tget(regs, n, I->x));
        if (!ok) *flag = 0;
        break;
      }
      case 'j':
        a_cnj(z, tget(regs, n, I->x));
        break;
      case 'r': {
        int ok = a_sqrt(z, tget(regs, n, I->x));
        if (!ok) *flag = 0;
        break;
      }
      default:
        die("unknown instruction");
    }
    if (!*flag) return n + 1;
  }
  return np;
}

/* ---------------------------------------------------------------- the record and the 24 inputs of a cell */
static mpz_t REC_pc[2], REC_rR[6], REC_rI[6];
static int REC_np[12];
static mpz_t *REC_P[12]; /* triples a b v */
static int HAVE_REC;
static mpz_t TCH, NCH, CWv;

static void dnS(mpz_t z, const mpz_t c) { mpz_mul_2exp(z, c, (unsigned long)(KS - 80)); }
static void upS(mpz_t z, const mpz_t r) {
  mpz_abs(z, r);
  mpz_mul_2exp(z, z, (unsigned long)(KS - 80));
}
static void linC2(CT *z, const mpz_t c, const mpz_t h, int t) {
  mpz_t c2, h2;
  mpz_init(c2);
  mpz_init(h2);
  dnS(c2, c);
  dnS(h2, h);
  plin(&z->re, c2, h2, t);
  mpz_add_ui(z->re.e, z->re.e, 2);
  pm_zero(&z->im);
  mpz_clear(c2);
  mpz_clear(h2);
}
static void restC2(CT *z, const mpz_t re, const mpz_t im, const mpz_t e) {
  mpz_t u;
  mpz_init(u);
  ccstD(z, re, im, 80);
  upS(u, e);
  caddErr(z, u, u);
  mpz_clear(u);
}
static void cpowC(CT *r, const CT *dv, long n) {
  ccst_si(r, 1, 0);
  for (long i = 0; i < n; i++) cmulC(r, r, dv);
}
static void polyC(CT *acc, const CT *d0, const CT *d1, int np, mpz_t *P) { /* right fold of cadd (monoC m) */
  CT m, p0, p1, cc;
  ct_init(&m);
  ct_init(&p0);
  ct_init(&p1);
  ct_init(&cc);
  mpz_t zero;
  mpz_init(zero);
  ct_zero(acc);
  for (int q = np - 1; q >= 0; q--) {
    long a = mpz_get_si(P[3 * q]), b = mpz_get_si(P[3 * q + 1]);
    ccstD(&cc, P[3 * q + 2], zero, 80);
    cpowC(&p0, d0, a);
    cmulC(&m, &cc, &p0);
    cpowC(&p1, d1, b);
    cmulC(&m, &m, &p1);
    cadd(acc, &m, acc);
  }
  ct_clear(&m);
  ct_clear(&p0);
  ct_clear(&p1);
  ct_clear(&cc);
  mpz_clear(zero);
}
static void centreC(CT *z, const CT *d0, const CT *d1, int j) {
  CT pr, pi, t;
  ct_init(&pr);
  ct_init(&pi);
  ct_init(&t);
  mpz_t zero, one;
  mpz_init(zero);
  mpz_init_set_ui(one, 1);
  polyC(&pr, d0, d1, REC_np[j], REC_P[j]);
  polyC(&pi, d0, d1, REC_np[6 + j], REC_P[6 + j]);
  ckmul(&t, &pi, zero, one);
  cadd(z, &pr, &t);
  ct_clear(&pr);
  ct_clear(&pi);
  ct_clear(&t);
  mpz_clear(zero);
  mpz_clear(one);
}
/* returns 0 when one of the two square roots has no enclosure */
static int build_env(const mpz_t *o, const mpz_t *hb, const mpz_t *ks, const mpz_t tc, const mpz_t ht) {
  CT d0, d1;
  ct_init(&d0);
  ct_init(&d1);
  mpz_t t, z0, sc;
  mpz_init(t);
  mpz_init(z0);
  mpz_init(sc);
  linC2(&d0, o[0], hb[0], 0);
  linC2(&d1, o[1], hb[1], 1);
  for (int i = 0; i < 24; i++) {
    AFF *E = &ENV[i];
    plain(E);
    if (i < 2) {
      mpz_add(t, REC_pc[i], o[i]);
      linC2(&E->c, t, hb[i], i);
    } else if (i < 8) {
      int j = i - 2;
      centreC(&E->c, &d0, &d1, j);
      E->alen = NS; /* the unknown j itself */
      memset(E->pres, 0, NS);
      E->pres[j] = 1;
      ccst_si(&E->a[j], 1, 0);
    } else {
      int jj = i - 8; /* rdR ks jj */
      mpz_set_ui(z0, 0);
      if (jj == 0)
        restC2(&E->c, TCH, z0, TCH);
      else if (jj == 1)
        restC2(&E->c, NCH, z0, NCH);
      else if (jj == 2)
        restC2(&E->c, z0, z0, SC80);
      else if (jj == 13)
        restC2(&E->c, ks[0], z0, z0);
      else if (jj == 14)
        restC2(&E->c, ks[1], z0, z0);
      else if (jj == 15)
        restC2(&E->c, ks[2], z0, z0);
      else
        restC2(&E->c, z0, z0, z0);
    }
  }
  /* input 8 = t, along the third axis */
  plain(&ENV[8]);
  linC2(&ENV[8].c, tc, ht, 2);
  int ok = 1;
  { /* inputs 11 to 14: i, w = exp(2 pi i / 3), and the square roots of (1 + t^2)(t^2 + w) and (1 + t^2)(t^2 - 1 - w) */
    CT W, tT, TT, A, g13, g14, u, v, one;
    ct_init(&W);
    ct_init(&tT);
    ct_init(&TT);
    ct_init(&A);
    ct_init(&g13);
    ct_init(&g14);
    ct_init(&u);
    ct_init(&v);
    ct_init(&one);
    mpz_set_ui(z0, 0);
    plain(&ENV[11]);
    ccstD(&ENV[11].c, z0, SC80, 80); /* F.ccstD(K, 0, SC80, 80) */
    mpz_set_ui(sc, 1);
    mpz_mul_2exp(sc, sc, 79);
    mpz_neg(sc, sc);       /* -(2^79) */
    mpz_set_ui(t, 1);      /* e = 1 */
    restC2(&W, sc, CWv, t);
    plain(&ENV[12]);
    ct_set(&ENV[12].c, &W);
    linC2(&tT, tc, ht, 2);
    cmulC(&TT, &tT, &tT);
    ccst_si(&one, 1, 0);
    cadd(&A, &one, &TT);
    cadd(&u, &TT, &W);
    cmulC(&g13, &A, &u);
    ccst_si(&one, -1, 0);
    csub(&v, &one, &W);
    cadd(&u, &TT, &v);
    cmulC(&g14, &A, &u);
    int ok13 = csqrt_ok(&u, &g13);
    int ok14 = 0;
    if (ok13) ok14 = csqrt_ok(&v, &g14);
    if (!(ok13 && ok14)) {
      ok = 0;
    } else {
      plain(&ENV[13]);
      ct_set(&ENV[13].c, &u);
      plain(&ENV[14]);
      ct_set(&ENV[14].c, &v);
    }
    ct_clear(&W);
    ct_clear(&tT);
    ct_clear(&TT);
    ct_clear(&A);
    ct_clear(&g13);
    ct_clear(&g14);
    ct_clear(&u);
    ct_clear(&v);
    ct_clear(&one);
  }
  if (ok && TURNED) {
    /* inputs 0 and 1 are the difference and the sum of the two parameters of the record */
    CT s0, s1;
    ct_init(&s0);
    ct_init(&s1);
    csub(&s0, &ENV[0].c, &ENV[1].c);
    cadd(&s1, &ENV[0].c, &ENV[1].c);
    plain(&ENV[0]);
    ct_set(&ENV[0].c, &s0);
    plain(&ENV[1]);
    ct_set(&ENV[1].c, &s1);
    ct_clear(&s0);
    ct_clear(&s1);
  }
  ct_clear(&d0);
  ct_clear(&d1);
  mpz_clear(t);
  mpz_clear(z0);
  mpz_clear(sc);
  return ok;
}

/* ---------------------------------------------------------------- parsing */
static char *LINE;
static char *tok_next(char **p) {
  char *s = *p;
  while (*s == ' ' || *s == '\t') s++;
  if (*s == 0 || *s == '\n') return NULL;
  char *t = s;
  while (*s && *s != ' ' && *s != '\t' && *s != '\n') s++;
  if (*s) *s++ = 0;
  *p = s;
  return t;
}
static void tok_mpz(char **p, mpz_t z) {
  char *t = tok_next(p);
  if (!t || mpz_set_str(z, t, 10) != 0) die("bad integer token");
}
static long tok_long(char **p) {
  char *t = tok_next(p);
  if (!t) die("missing token");
  return strtol(t, NULL, 10);
}
static void read_init(const char *path) {
  FILE *f = fopen(path, "r");
  if (!f) die("cannot open the calculation");
  char *p, *t;
  if (!fgets(LINE, LINEMAX, f)) die("KIT line");
  p = LINE;
  t = tok_next(&p);
  if (!t || strcmp(t, "KIT")) die("KIT");
  int D = (int)tok_long(&p), S = (int)tok_long(&p), W = (int)tok_long(&p);
  EXACT = (int)tok_long(&p);
  TURNED = (int)tok_long(&p);
  CHART = (int)tok_long(&p);
  SECOND = (int)tok_long(&p);
  kit_init(D, S, W);
  if (!fgets(LINE, LINEMAX, f)) die("init: PROG line");
  p = LINE;
  t = tok_next(&p);
  if (!t || strcmp(t, "PROG")) die("init: PROG");
  NPROG = (int)tok_long(&p);
  PROG = calloc((size_t)NPROG, sizeof(INS));
  for (int n = 0; n < NPROG; n++) {
    if (!fgets(LINE, LINEMAX, f)) die("init: short PROG");
    p = LINE;
    t = tok_next(&p);
    INS *I = &PROG[n];
    mpz_init(I->k1);
    mpz_init(I->k2);
    I->op = t[0];
    switch (I->op) {
      case 'v':
        I->x = (int)tok_long(&p);
        break;
      case '-': /* a value that no enclosure needs */
        break;
      case 'c':
        tok_mpz(&p, I->k1);
        tok_mpz(&p, I->k2);
        break;
      case 'd':
        tok_mpz(&p, I->k1);
        tok_mpz(&p, I->k2);
        I->e = tok_long(&p);
        break;
      case 'a':
      case 's':
      case 'm':
        I->x = (int)tok_long(&p);
        I->y = (int)tok_long(&p);
        break;
      case 'n':
      case 'i':
      case 'j':
      case 'r':
        I->x = (int)tok_long(&p);
        break;
      case 'k':
        I->x = (int)tok_long(&p);
        tok_mpz(&p, I->k1);
        tok_mpz(&p, I->k2);
        break;
      case 'p':
        I->x = (int)tok_long(&p);
        I->e = tok_long(&p);
        break;
      default:
        die("init: unknown op");
    }
  }
  if (!fgets(LINE, LINEMAX, f)) die("init: SLOTS line");
  p = LINE;
  t = tok_next(&p);
  if (!t || strcmp(t, "SLOTS")) die("init: SLOTS");
  NSLOT = (int)tok_long(&p);
  SLOTREG = calloc((size_t)NSLOT, sizeof(int));
  for (int s = 0; s < NSLOT; s++) {
    if (!fgets(LINE, LINEMAX, f)) die("init: short SLOTS");
    p = LINE;
    SLOTREG[s] = (int)tok_long(&p);
  }
  fclose(f);
}
static void read_rec(char *p) {
  for (int i = 0; i < 2; i++) tok_mpz(&p, REC_pc[i]);
  for (int i = 0; i < 6; i++) tok_mpz(&p, REC_rR[i]);
  for (int i = 0; i < 6; i++) tok_mpz(&p, REC_rI[i]);
  for (int j = 0; j < 12; j++) {
    if (REC_P[j]) {
      for (int q = 0; q < 3 * REC_np[j]; q++) mpz_clear(REC_P[j][q]);
      free(REC_P[j]);
    }
    REC_np[j] = (int)tok_long(&p);
    REC_P[j] = calloc((size_t)(3 * REC_np[j] + 1), sizeof(mpz_t));
    for (int q = 0; q < 3 * REC_np[j]; q++) {
      mpz_init(REC_P[j][q]);
      tok_mpz(&p, REC_P[j][q]);
    }
  }
  /* radM2: rs_j = upS(max(rR_j, rI_j)) */
  for (int j = 0; j < NS; j++) upS(RS[j], mpz_cmp(REC_rR[j], REC_rI[j]) >= 0 ? REC_rR[j] : REC_rI[j]);
  HAVE_REC = 1;
}

/* ---------------------------------------------------------------- one cell */
static void put(const mpz_t x) {
  putchar(' ');
  mpz_out_str(stdout, 10, x);
}
static void do_cell(char *p) {
  mpz_t o[2], hb[2], ks[3], tc, ht, cr, ci, rr, ri;
  mpz_init(tc);
  mpz_init(ht);
  mpz_init(cr);
  mpz_init(ci);
  mpz_init(rr);
  mpz_init(ri);
  for (int i = 0; i < 2; i++) mpz_init(o[i]), mpz_init(hb[i]);
  for (int i = 0; i < 2; i++) tok_mpz(&p, o[i]);
  for (int i = 0; i < 2; i++) tok_mpz(&p, hb[i]);
  for (int i = 0; i < 3; i++) mpz_init(ks[i]), tok_mpz(&p, ks[i]);
  tok_mpz(&p, tc);
  tok_mpz(&p, ht);
  int flag = 0, n = 0;
  UNSURE = 0;
  if (!HAVE_REC) die("CELL before REC");
  if (build_env((const mpz_t *)o, (const mpz_t *)hb, (const mpz_t *)ks, tc, ht)) {
    flag = 1;
    if (CHART) { /* inputs 3, 4, 7 <- 1 / z3, z4 / z3, z7 / z3 */
      flag = a_inv(&FRONT, &ENV[3]);
      a_mul(&HOLD, &ENV[4], &FRONT);
      aff_set(&ENV[4], &HOLD);
      a_mul(&HOLD, &ENV[7], &FRONT);
      aff_set(&ENV[7], &HOLD);
      aff_set(&ENV[3], &FRONT);
    }
    if (flag) n = akvalues(REGS, ENV, 24, PROG, NPROG, &flag);
  }
  if (UNSURE || !flag)
    printf("NO %s", UNSURE ? UNSURE_WHY : n ? "an inverse or a root without enclosure" : "a root of the inputs without enclosure");
  else {
    CT T, D, C;
    ct_init(&T), ct_init(&D), ct_init(&C);
    printf("OK");
    for (int s = 0; s < NSLOT; s++) { /* middle = the constant digits, radius = what is left */
      collapse(&T, &REGS[SLOTREG[s]]);
      mpz_set(cr, T.re.c[0]);
      mpz_set(ci, T.im.c[0]);
      if (!EXACT) { /* to the next multiple of 2^-80 */
        unsigned long k = (unsigned long)(KS - 80);
        mpz_set_ui(rr, 1);
        mpz_mul_2exp(rr, rr, k - 1);
        mpz_add(cr, cr, rr);
        mpz_fdiv_q_2exp(cr, cr, k);
        mpz_add(ci, ci, rr);
        mpz_fdiv_q_2exp(ci, ci, k);
      }
      ccstD(&C, cr, ci, EXACT ? KS : 80);
      csub(&D, &T, &C);
      mag1(rr, &D.re);
      mag1(ri, &D.im);
      printf(" %d", SLOTREG[s]);
      put(cr);
      put(ci);
      printf(" %d", EXACT ? KS : 80);
      put(rr);
      put(ri);
    }
    ct_clear(&T), ct_clear(&D), ct_clear(&C);
  }
  putchar('\n');
  for (int i = 0; i < 2; i++) mpz_clear(o[i]), mpz_clear(hb[i]);
  for (int i = 0; i < 3; i++) mpz_clear(ks[i]);
  mpz_clear(tc);
  mpz_clear(ht);
  mpz_clear(cr);
  mpz_clear(ci);
  mpz_clear(rr);
  mpz_clear(ri);
}

static void scratch_init(void) {
  mpz_init(PQ_t);
  mpz_init(PQ_m);
  mpz_init(PS_a);
  mpz_init(PS_t);
  mpz_init(PS_m);
  mpz_init(PC_a);
  mpz_init(PL_s);
  mpz_init(PL_c);
  mpz_init(PL_h);
  mpz_init(PD_q);
  mpz_init(CC_v);
  pm_init(&CK_p1);
  pm_init(&CK_p2);
  pm_init(&CK_p3);
  pm_init(&CK_p4);
  for (int k = 0; k < NMMAX; k++) {
    mpz_init(CM_s[k]);
    mpz_init(CM_k1[k]);
    mpz_init(CM_k2[k]);
    mpz_init(CM_k3[k]);
    mpz_init(CM_re[k]);
    mpz_init(CM_im[k]);
  }
  mpz_init(CM_acc);
  for (int q = 0; q < 4; q++)
    for (int d = 0; d < DMAX + 2; d++) {
      mpz_init(CM_L[q][d]);
      mpz_init(CM_T[q][d]);
    }
  mpz_init(CM_t);
  mpz_init(CM_h);
  mpz_init(CM_ere);
  mpz_init(CM_eim);
  mpz_init(CM_x);
  for (int j = 0; j < NS; j++) mpz_init(RS[j]);
  mpz_init(AF_t);
  mpz_init(AF_u);
  mpz_init(AF_v);
  mpz_init(AF_w);
  ct_init(&AM_t1);
  ct_init(&AM_t2);
  for (int i = 0; i < 2; i++) mpz_init(REC_pc[i]);
  for (int i = 0; i < 6; i++) mpz_init(REC_rR[i]), mpz_init(REC_rI[i]);
  mpz_init_set_str(TCH, "141670994486089356410880", 10);
  mpz_init_set_str(NCH, "1360041547066457821544448", 10);
  mpz_init_set_str(CWv, "1046960471077192669696698", 10);
  aff_init(&FRONT);
  aff_init(&HOLD);
  for (int i = 0; i < 24; i++) aff_init(&ENV[i]);
}

int main(int argc, char **argv) {
  if (argc < 2) die("usage: hulls CALCULATION");
  LINE = malloc(LINEMAX);
  scratch_init();
  read_init(argv[1]);
  REGS = calloc((size_t)NPROG, sizeof(AFF));
  for (int i = 0; i < NPROG; i++)
    if (PROG[i].op != '-') aff_init(&REGS[i]);
  puts("READY");
  fflush(stdout);
  while (fgets(LINE, LINEMAX, stdin)) {
    char *p = LINE, *t = tok_next(&p);
    if (!t) continue;
    if (!strcmp(t, "REC")) {
      read_rec(p);
      puts("RECOK");
    } else if (!strcmp(t, "CELL"))
      do_cell(p);
    else
      die("unknown command");
    fflush(stdout);
  }
  return 0;
}
