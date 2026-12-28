/* second.c: bounds of the Krawczyk operator over a box by second slopes, whole numbers only.
   A quantity is a polynomial of degree at most D in the k deviations q of the parameters from the centre of the box, with whole coefficients (scale SC = 2^80), and one
   error e, a whole number.  Sums work coefficient by coefficient and add the errors.  A product is multiplied out exactly; coefficients of degree at most D are divided by SC
   and rounded down, those of higher degree go into the error, cdiv(cdiv(|c|, SC) h^m, SC^|m|) each (cdiv = quotient rounded up, h = half widths of the box); the errors of the
   factors give cdiv(mag_a e_b + mag_b e_a + e_a e_b, SC), and 1 + rsum pays for the roundings, rsum = sum over 1 <= |m| <= D of cdiv(h^m, SC^|m|) + 1.
   mag = sum of cdiv(|c| h^m, SC^|m|) over all monomials, plus e.
   Coefficients below 2^120 are kept in 128-bit numbers and multiplied in 256-bit sums; larger ones go to GMP.
   This program works with the second slopes T of the equations: the slopes of the slopes by the 2n unknowns of the pair of points (n = 6).  With them the bound on I - Y S is linear in
   the radii.  For a box: the coefficients of every node of the graph T, of every product with Y, and their magnitudes, once.  For radii r: the errors, and the increments
     MI[a][b] = sum_jj cdiv(magR(jj, a, b) rR_jx + magR(jj, a, pair(b)) rI_jx, SC),   pair(b) = b + n if b < n else b - n,   rows a < n only
   (the rows a >= n follow from the complex structure of Y).  Variables of a second pair of points stand for the centre and carry no radius.
   It reads from stdin and answers on stdout:
     'DAG nn' + nn lines (C re im | V t | A a b | S a b | M a b | N a | J a); 'TINFO k n'; 'JL jj_0 .. jj_{2n-1}'; 'ENT' + (2n) n n entry nodes (jj, then c, then b)    -> 'READY'
     'BOX G pc(k) h(k) cR(n) cI(n) V(2n k) Y(2n 2n) Y1(k 2n 2n)'                          -> 'BOXOK'
     'BND rR(n) rI(n)'                                                                   -> 'MI m_00 .. m_{n-1 2n-1}'
     'Q'
*/
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <gmp.h>

static void die(const char *s) {
  fprintf(stdout, "ERR %s\n", s);
  fflush(stdout);
  exit(2);
}

#define KMAX 6
#define SCB 80
#define MMAX 64      /* max monomials of degree <= D */
#define LMAX 48      /* limb buffer size for bounds */
#define ACCN 12      /* limb accumulator for sums of bounds */

typedef __int128 i128;
typedef unsigned __int128 u128;
static const i128 NLIM = ((i128)1) << 120;

static int K, DEG, M, M2;
static int (*MON)[KMAX];
static int *MDEG;
static int *PIDX;
static mpz_t *HNUM;                  /* h^m (mpz) for every monomial of the 2D list */
static mp_limb_t (*HL)[LMAX];        /* h^m limbs */
static int *HN;                      /* h^m limb count (0 when h^m = 0) */
static int HBIG;                     /* some h^m does not fit LMAX - 8 limbs: narrow bounds use mpz */
static mpz_t RSUM, TA, TB, TC, TD, TE, TF;
static mpz_t *FULL;
static unsigned char *FULLSET;
static int CUR_K = -1, CUR_D = -1;

typedef struct {
  int nar;      /* 1: cn valid (every |c| < 2^120); 0: cw valid */
  i128 *cn;
  mpz_t *cw;
  mpz_t e;
  mpz_t pm;
  int pmv;
} TM;
typedef struct {
  TM re, im;
} CT;

static inline void tm_dirty(TM *x) { x->pmv = 0; }

static void mpz_set_i128(mpz_t z, i128 v) {
  if (!v) {
    mpz_set_ui(z, 0);
    return;
  }
  int neg = v < 0;
  u128 u = neg ? (u128)(-v) : (u128)v;
  mp_limb_t *L = mpz_limbs_write(z, 2);
  L[0] = (mp_limb_t)u;
  L[1] = (mp_limb_t)(u >> 64);
  int n = L[1] ? 2 : 1;
  mpz_limbs_finish(z, neg ? -n : n);
}
static int mpz_get_narrow(const mpz_t z, i128 *out) { /* 1 when |z| < 2^120 */
  int s = mpz_sgn(z);
  if (!s) {
    *out = 0;
    return 1;
  }
  if (mpz_sizeinbase(z, 2) > 120) return 0;
  u128 u = (u128)mpz_getlimbn(z, 0);
  if (mpz_size(z) > 1) u |= ((u128)mpz_getlimbn(z, 1)) << 64;
  *out = s < 0 ? -(i128)u : (i128)u;
  return 1;
}

static void tm_init(TM *x) {
  x->cn = calloc((size_t)M, sizeof(i128));
  x->cw = malloc(sizeof(mpz_t) * (size_t)M);
  for (int i = 0; i < M; i++) mpz_init(x->cw[i]);
  mpz_init(x->e);
  mpz_init(x->pm);
  x->nar = 1;
  x->pmv = 0;
}
static void tm_clear(TM *x) {
  for (int i = 0; i < M; i++) mpz_clear(x->cw[i]);
  free(x->cw);
  free(x->cn);
  mpz_clear(x->e);
  mpz_clear(x->pm);
}
static void tm_widen(TM *x) {
  if (!x->nar) return;
  for (int i = 0; i < M; i++) mpz_set_i128(x->cw[i], x->cn[i]);
  x->nar = 0;
}
static void tm_try_narrow(TM *x) {
  if (x->nar) return;
  i128 t[MMAX];
  for (int i = 0; i < M; i++)
    if (!mpz_get_narrow(x->cw[i], &t[i])) return;
  memcpy(x->cn, t, sizeof(i128) * (size_t)M);
  x->nar = 1;
}
static void ct_init(CT *x) {
  tm_init(&x->re);
  tm_init(&x->im);
}
static void tm_set(TM *z, const TM *x) {
  if (z == x) return;
  if (x->nar)
    memcpy(z->cn, x->cn, sizeof(i128) * (size_t)M);
  else
    for (int i = 0; i < M; i++) mpz_set(z->cw[i], x->cw[i]);
  z->nar = x->nar;
  mpz_set(z->e, x->e);
  tm_dirty(z);
}
static void tm_zero(TM *z) {
  memset(z->cn, 0, sizeof(i128) * (size_t)M);
  z->nar = 1;
  mpz_set_ui(z->e, 0);
  tm_dirty(z);
}
static void tm_set_coef(TM *z, int i, const mpz_t v) {
  if (z->nar) {
    i128 t;
    if (mpz_get_narrow(v, &t)) {
      z->cn[i] = t;
      tm_dirty(z);
      return;
    }
    tm_widen(z);
  }
  mpz_set(z->cw[i], v);
  tm_dirty(z);
}
static void tm_addsub(TM *z, TM *a, TM *b, int sub) {
  if (a->nar && b->nar) {
    i128 r[MMAX];
    int ok = 1;
    for (int i = 0; i < M; i++) {
      r[i] = sub ? a->cn[i] - b->cn[i] : a->cn[i] + b->cn[i];
      if (r[i] <= -NLIM || r[i] >= NLIM) ok = 0;
    }
    if (ok) {
      memcpy(z->cn, r, sizeof(i128) * (size_t)M);
      z->nar = 1;
    } else {
      for (int i = 0; i < M; i++) mpz_set_i128(z->cw[i], r[i]);
      z->nar = 0;
    }
  } else {
    for (int i = 0; i < M; i++) {
      const mpz_t *pa, *pb;
      if (a->nar) {
        mpz_set_i128(TE, a->cn[i]);
        pa = &TE;
      } else
        pa = &a->cw[i];
      if (b->nar) {
        mpz_set_i128(TF, b->cn[i]);
        pb = &TF;
      } else
        pb = &b->cw[i];
      if (sub)
        mpz_sub(z->cw[i], *pa, *pb);
      else
        mpz_add(z->cw[i], *pa, *pb);
    }
    z->nar = 0;
  }
  mpz_add(z->e, a->e, b->e);
  tm_dirty(z);
}
static void tm_add(TM *z, TM *a, TM *b) { tm_addsub(z, a, b, 0); }
static void tm_sub(TM *z, TM *a, TM *b) { tm_addsub(z, a, b, 1); }
static void tm_neg(TM *z, TM *a) {
  if (a->nar) {
    for (int i = 0; i < M; i++) z->cn[i] = -a->cn[i];
    z->nar = 1;
  } else {
    for (int i = 0; i < M; i++) mpz_neg(z->cw[i], a->cw[i]);
    z->nar = 0;
  }
  mpz_set(z->e, a->e);
  tm_dirty(z);
}

/* ---------------------------------------------------------------- bounds on limbs */
/* acc (ACCN limbs) += cdiv(u * h^m, 2^(80 |m|)), u = un limbs (top limb nonzero, un >= 1); returns 0 when a buffer would overflow */
static int acc_add_bound(mp_limb_t *acc, const mp_limb_t *u, int un, int m) {
  int s = SCB * MDEG[m];
  mp_limb_t prod[2 * LMAX];
  const mp_limb_t *q;
  int qn;
  mp_limb_t qb[2 * LMAX];
  int rem = 0;
  if (!s) {
    q = u;
    qn = un;
  } else {
    int hn = HN[m];
    if (!hn) return 1; /* h^m = 0: bound 0 */
    if (un + hn > 2 * LMAX) return 0;
    if (un >= hn)
      mpn_mul(prod, u, (mp_size_t)un, HL[m], (mp_size_t)hn);
    else
      mpn_mul(prod, HL[m], (mp_size_t)hn, u, (mp_size_t)un);
    int pn = un + hn;
    int ls = s / 64, bs = s % 64;
    for (int i = 0; i < ls && i < pn; i++)
      if (prod[i]) {
        rem = 1;
        break;
      }
    if (!rem && bs && ls < pn && (prod[ls] & ((((mp_limb_t)1) << bs) - 1))) rem = 1;
    if (ls >= pn) {
      qn = 0;
      q = qb;
    } else {
      qn = pn - ls;
      if (bs)
        mpn_rshift(qb, prod + ls, (mp_size_t)qn, (unsigned)bs);
      else
        memcpy(qb, prod + ls, sizeof(mp_limb_t) * (size_t)qn);
      q = qb;
    }
  }
  while (qn > 0 && !q[qn - 1]) qn--;
  if (qn > ACCN - 1) return 0;
  if (qn) {
    mp_limb_t cy = mpn_add_n(acc, acc, q, (mp_size_t)qn);
    if (cy) {
      if (qn >= ACCN) return 0;
      cy = mpn_add_1(acc + qn, acc + qn, (mp_size_t)(ACCN - qn), cy);
      if (cy) return 0;
    }
  }
  if (rem) {
    if (mpn_add_1(acc, acc, ACCN, 1)) return 0;
  }
  return 1;
}
static void acc_to_mpz(mpz_t z, const mp_limb_t *acc) {
  int n = ACCN;
  while (n > 0 && !acc[n - 1]) n--;
  if (!n) {
    mpz_set_ui(z, 0);
    return;
  }
  mp_limb_t *L = mpz_limbs_write(z, n);
  memcpy(L, acc, sizeof(mp_limb_t) * (size_t)n);
  mpz_limbs_finish(z, n);
}

/* mono_bound(coef, m) = cdiv(|coef| h^m, SC^|m|), added into acc (mpz path) */
static void add_mono_bound(mpz_t acc, const mpz_t coef, int m) {
  if (!mpz_sgn(coef)) return;
  mpz_abs(TE, coef);
  if (MDEG[m]) {
    mpz_mul(TE, TE, HNUM[m]);
    mpz_cdiv_q_2exp(TE, TE, (mp_bitcnt_t)(SCB * MDEG[m]));
  }
  mpz_add(acc, acc, TE);
}
static void tm_mag_poly(mpz_t out, TM *a) {
  if (!a->pmv) {
    int done = 0;
    if (a->nar && !HBIG) {
      mp_limb_t acc[ACCN];
      memset(acc, 0, sizeof acc);
      int ok = 1;
      for (int i = 0; i < M && ok; i++) {
        i128 c = a->cn[i];
        if (!c) continue;
        u128 u = c < 0 ? (u128)(-c) : (u128)c;
        mp_limb_t ul[2] = {(mp_limb_t)u, (mp_limb_t)(u >> 64)};
        ok = acc_add_bound(acc, ul, ul[1] ? 2 : 1, i);
      }
      if (ok) {
        acc_to_mpz(a->pm, acc);
        done = 1;
      }
    }
    if (!done) {
      mpz_set_ui(a->pm, 0);
      if (a->nar) {
        for (int i = 0; i < M; i++)
          if (a->cn[i]) {
            mpz_set_i128(TF, a->cn[i]);
            add_mono_bound(a->pm, TF, i);
          }
      } else
        for (int i = 0; i < M; i++) add_mono_bound(a->pm, a->cw[i], i);
    }
    a->pmv = 1;
  }
  mpz_set(out, a->pm);
}
static void tm_mag(mpz_t out, TM *a) {
  tm_mag_poly(out, a);
  mpz_add(out, out, a->e);
}

/* ---------------------------------------------------------------- products */
typedef struct {
  uint64_t w[4];
} A256;
static A256 *ACC;
typedef struct {
  u128 lo, hi;
} U256;
static U256 (*AC2)[2];
/* acc += a * b, a, b < 2^120 (product < 2^240; <= 64 products per sum stay < 2^246) */
static inline void acc_prod(U256 *acc, u128 a, u128 b) {
  uint64_t a0 = (uint64_t)a, a1 = (uint64_t)(a >> 64), b0 = (uint64_t)b, b1 = (uint64_t)(b >> 64);
  u128 lo = (u128)a0 * b0;
  u128 mid = (u128)a0 * b1 + (u128)a1 * b0;
  u128 hi = (u128)a1 * b1;
  u128 plo = lo + (mid << 64);
  u128 phi = hi + (mid >> 64) + (plo < lo);
  u128 nlo = acc->lo + plo;
  acc->hi += phi + (nlo < plo);
  acc->lo = nlo;
}
static inline void a256_addsub(A256 *acc, u128 a, u128 b, int neg) {
  uint64_t a0 = (uint64_t)a, a1 = (uint64_t)(a >> 64), b0 = (uint64_t)b, b1 = (uint64_t)(b >> 64);
  u128 lo = (u128)a0 * b0, mid = (u128)a0 * b1 + (u128)a1 * b0, hi = (u128)a1 * b1; /* a, b < 2^120: mid < 2^121 */
  uint64_t p[4];
  p[0] = (uint64_t)lo;
  u128 t = (lo >> 64) + (uint64_t)mid;
  p[1] = (uint64_t)t;
  t = (t >> 64) + (mid >> 64) + (uint64_t)hi;
  p[2] = (uint64_t)t;
  t = (t >> 64) + (hi >> 64);
  p[3] = (uint64_t)t;
  if (!neg) {
    u128 c = 0;
    for (int i = 0; i < 4; i++) {
      c += (u128)acc->w[i] + p[i];
      acc->w[i] = (uint64_t)c;
      c >>= 64;
    }
  } else {
    uint64_t br = 0;
    for (int i = 0; i < 4; i++) {
      u128 d = (u128)acc->w[i] - p[i] - br;
      acc->w[i] = (uint64_t)d;
      br = (uint64_t)(d >> 64) & 1;
    }
  }
}
static void a256_to_mpz(mpz_t z, const A256 *acc) {
  uint64_t w[4];
  int neg = (acc->w[3] >> 63) & 1;
  if (!neg)
    memcpy(w, acc->w, sizeof w);
  else {
    uint64_t c = 1;
    for (int i = 0; i < 4; i++) {
      u128 s = (u128)(~acc->w[i]) + c;
      w[i] = (uint64_t)s;
      c = (uint64_t)(s >> 64);
    }
  }
  int n = 4;
  while (n > 0 && !w[n - 1]) n--;
  if (!n) {
    mpz_set_ui(z, 0);
    return;
  }
  mp_limb_t *L = mpz_limbs_write(z, n);
  for (int i = 0; i < n; i++) L[i] = w[i];
  mpz_limbs_finish(z, neg ? -n : n);
}
/* error part shared by both paths: R->e = hi + cdiv(ma e_b + mb e_a + e_a e_b, SC) + 1 + rsum  (hi in TA) */
static void mul_err(mpz_t re, TM *a, TM *b) {
  tm_mag_poly(TB, a);
  tm_mag_poly(TC, b);
  mpz_mul(TD, TB, b->e);
  mpz_addmul(TD, TC, a->e);
  mpz_addmul(TD, a->e, b->e);
  mpz_cdiv_q_2exp(TD, TD, SCB);
  mpz_add(re, TA, TD);
  mpz_add_ui(re, re, 1);
  mpz_add(re, re, RSUM);
}
static int NOERR = 0; /* polynomial parts only (errors not needed in the skeleton) */
static TM MUL_R, WA, WB;
/* WIDE path (on mpz): a, b wide (callers widen copies first) */
static void tm_mul_wide(TM *z, TM *a, TM *b) {
  int ia[MMAX], ib[MMAX], na = 0, nb = 0;
  for (int i = 0; i < M; i++) {
    if (mpz_sgn(a->cw[i])) ia[na++] = i;
    if (mpz_sgn(b->cw[i])) ib[nb++] = i;
  }
  memset(FULLSET, 0, (size_t)M2);
  for (int x = 0; x < na; x++)
    for (int y = 0; y < nb; y++) {
      int m = PIDX[ia[x] * M + ib[y]];
      if (!FULLSET[m]) {
        FULLSET[m] = 1;
        mpz_mul(FULL[m], a->cw[ia[x]], b->cw[ib[y]]);
      } else
        mpz_addmul(FULL[m], a->cw[ia[x]], b->cw[ib[y]]);
    }
  TM *R = &MUL_R;
  R->nar = 0;
  for (int i = 0; i < M; i++) mpz_set_ui(R->cw[i], 0);
  mpz_set_ui(TA, 0);
  for (int m = 0; m < M2; m++) {
    if (!FULLSET[m]) continue;
    if (m < M)
      mpz_fdiv_q_2exp(R->cw[m], FULL[m], SCB);
    else {
      mpz_abs(TB, FULL[m]);
      mpz_cdiv_q_2exp(TB, TB, SCB);
      add_mono_bound(TA, TB, m);
    }
  }
  if (NOERR)
    mpz_set_ui(R->e, 0);
  else
    mul_err(R->e, a, b);
  z->nar = 0;
  for (int i = 0; i < M; i++) mpz_swap(z->cw[i], R->cw[i]);
  mpz_swap(z->e, R->e);
  tm_dirty(z);
  tm_try_narrow(z);
}
static void tm_mul(TM *z, TM *a, TM *b) {
  if (!(a->nar && b->nar) || HBIG) {
    TM *pa = a, *pb = b;
    if (a->nar) {
      tm_set(&WA, a);
      tm_widen(&WA);
      WA.pmv = 0;
      pa = &WA;
    }
    if (b->nar) {
      tm_set(&WB, b);
      tm_widen(&WB);
      WB.pmv = 0;
      pb = &WB;
    }
    /* mags of the originals are cached on a / b; the copies recompute the same values */
    tm_mul_wide(z, pa, pb);
    return;
  }
  int ia[MMAX], ib[MMAX], na = 0, nb = 0;
  u128 ua[MMAX], ub[MMAX];
  unsigned char sa[MMAX], sb[MMAX];
  for (int i = 0; i < M; i++) {
    i128 c = a->cn[i];
    if (c) {
      ia[na] = i;
      sa[na] = c < 0;
      ua[na] = c < 0 ? (u128)(-c) : (u128)c;
      na++;
    }
    c = b->cn[i];
    if (c) {
      ib[nb] = i;
      sb[nb] = c < 0;
      ub[nb] = c < 0 ? (u128)(-c) : (u128)c;
      nb++;
    }
  }
  memset(FULLSET, 0, (size_t)M2);
  for (int x = 0; x < na; x++) {
    const int *pr = PIDX + (size_t)ia[x] * (size_t)M;
    u128 av = ua[x];
    int as = sa[x];
    for (int y = 0; y < nb; y++) {
      int m = pr[ib[y]];
      if (!FULLSET[m]) {
        FULLSET[m] = 1;
        memset(AC2[m], 0, sizeof(U256) * 2);
      }
      acc_prod(&AC2[m][as ^ sb[y]], av, ub[y]); /* branchless: positive / negative products in separate sums */
    }
  }
  for (int m = 0; m < M2; m++) { /* signed sum = P - N as 256-bit two's complement */
    if (!FULLSET[m]) continue;
    U256 *P = &AC2[m][0], *Nn = &AC2[m][1];
    u128 dlo = P->lo - Nn->lo;
    u128 dhi = P->hi - Nn->hi - (P->lo < Nn->lo);
    ACC[m].w[0] = (uint64_t)dlo;
    ACC[m].w[1] = (uint64_t)(dlo >> 64);
    ACC[m].w[2] = (uint64_t)dhi;
    ACC[m].w[3] = (uint64_t)(dhi >> 64);
  }
  i128 kept[MMAX];
  memset(kept, 0, sizeof(i128) * (size_t)M);
  int wide = 0;
  mp_limb_t hacc[ACCN];
  memset(hacc, 0, sizeof hacc);
  int hok = 1;
  for (int m = 0; m < M2; m++) {
    if (!FULLSET[m]) continue;
    const uint64_t *w = ACC[m].w;
    if (m < M) {
      /* floor(c / 2^80) = arithmetic shift of the two's complement value */
      uint64_t r0 = (w[1] >> 16) | (w[2] << 48);
      uint64_t r1 = (w[2] >> 16) | (w[3] << 48);
      uint64_t r2 = (uint64_t)((int64_t)w[3] >> 16);
      i128 v = (i128)(((u128)r1 << 64) | r0);
      if (r2 != (uint64_t)((int64_t)r1 >> 63) || v <= -NLIM || v >= NLIM) wide = 1;
      kept[m] = v; /* valid only when !wide */
    } else if (hok) {
      /* |c| (256-bit magnitude), A = cdiv(|c|, 2^80), bound cdiv(A h^m, 2^(80|m|)) */
      uint64_t u[4];
      if ((w[3] >> 63) & 1) {
        uint64_t c = 1;
        for (int i = 0; i < 4; i++) {
          u128 s = (u128)(~w[i]) + c;
          u[i] = (uint64_t)s;
          c = (uint64_t)(s >> 64);
        }
      } else
        memcpy(u, w, sizeof u);
      int r = (u[0] != 0) || ((u[1] & 0xFFFFULL) != 0);
      mp_limb_t al[3];
      al[0] = (u[1] >> 16) | (u[2] << 48);
      al[1] = (u[2] >> 16) | (u[3] << 48);
      al[2] = u[3] >> 16;
      if (r) {
        u128 s0 = (u128)al[0] + 1;
        al[0] = (mp_limb_t)s0;
        if (s0 >> 64) {
          u128 s1 = (u128)al[1] + 1;
          al[1] = (mp_limb_t)s1;
          if (s1 >> 64) al[2] += 1;
        }
      }
      int an = 3;
      while (an > 0 && !al[an - 1]) an--;
      if (an) hok = acc_add_bound(hacc, al, an, m);
    }
  }
  TM *R = &MUL_R;
  if (!hok) {
    /* limb buffers too small (huge h): exact mpz hi */
    mpz_set_ui(TA, 0);
    for (int m = M; m < M2; m++) {
      if (!FULLSET[m]) continue;
      a256_to_mpz(FULL[m], &ACC[m]);
      mpz_abs(TB, FULL[m]);
      mpz_cdiv_q_2exp(TB, TB, SCB);
      add_mono_bound(TA, TB, m);
    }
  } else
    acc_to_mpz(TA, hacc);
  if (NOERR)
    mpz_set_ui(R->e, 0);
  else
    mul_err(R->e, a, b);
  if (!wide) {
    memcpy(z->cn, kept, sizeof(i128) * (size_t)M);
    z->nar = 1;
  } else {
    for (int m = 0; m < M; m++) {
      if (FULLSET[m]) {
        a256_to_mpz(FULL[m], &ACC[m]);
        mpz_fdiv_q_2exp(z->cw[m], FULL[m], SCB);
      } else
        mpz_set_ui(z->cw[m], 0);
    }
    z->nar = 0;
  }
  mpz_swap(z->e, R->e);
  tm_dirty(z);
}
static TM CM_a, CM_b;
static void ct_mul(CT *z, CT *x, CT *y) { /* z must not alias x / y */
  tm_mul(&CM_a, &x->re, &y->re);
  tm_mul(&CM_b, &x->im, &y->im);
  tm_sub(&z->re, &CM_a, &CM_b);
  tm_mul(&CM_a, &x->re, &y->im);
  tm_mul(&CM_b, &x->im, &y->re);
  tm_add(&z->im, &CM_a, &CM_b);
}
/* ct_mul recording the high-monomial bound (TA after each tm_mul) of the 4 products */
static void ct_mul_rec(CT *z, CT *x, CT *y, mpz_t *hi) {
  tm_mul(&CM_a, &x->re, &y->re);
  mpz_set(hi[0], TA);
  tm_mul(&CM_b, &x->im, &y->im);
  mpz_set(hi[1], TA);
  tm_sub(&z->re, &CM_a, &CM_b);
  tm_mul(&CM_a, &x->re, &y->im);
  mpz_set(hi[2], TA);
  tm_mul(&CM_b, &x->im, &y->re);
  mpz_set(hi[3], TA);
  tm_add(&z->im, &CM_a, &CM_b);
}
static mpz_t TG, TH;
/* product error from the recorded hi and the cached poly mags with the CURRENT errors (= mul_err) */
static void mul_err_cached(mpz_t out, const mpz_t hi, TM *a, TM *b) {
  tm_mag_poly(TB, a);
  tm_mag_poly(TC, b);
  mpz_mul(TD, TB, b->e);
  mpz_addmul(TD, TC, a->e);
  mpz_addmul(TD, a->e, b->e);
  mpz_cdiv_q_2exp(TD, TD, SCB);
  mpz_add(out, hi, TD);
  mpz_add_ui(out, out, 1);
  mpz_add(out, out, RSUM);
}

/* ---------------------------------------------------------------- context (k, h, D) */
static void build_tables(int k, int D) {
  if (k == CUR_K && D == CUR_D) return;
  if (CUR_K >= 0) die("one (k, deg) per process");
  if (k < 1 || k > KMAX || D < 0) die("bad k / deg");
  K = k;
  DEG = D;
  int cap = 1;
  for (int i = 1; i <= k; i++) cap = cap * (2 * D + i) / i;
  MON = malloc(sizeof(int[KMAX]) * (size_t)cap);
  MDEG = malloc(sizeof(int) * (size_t)cap);
  int n = 0, e[KMAX];
  for (int d = 0; d <= 2 * D; d++) {
    if (d == D + 1) M = n;
    memset(e, 0, sizeof e);
    for (;;) {
      int s = 0;
      for (int t = 0; t < k; t++) s += e[t];
      if (s == d) {
        memcpy(MON[n], e, sizeof e);
        MDEG[n] = d;
        n++;
      }
      int t = 0;
      while (t < k) {
        e[t]++;
        if (e[t] <= d) break;
        e[t] = 0;
        t++;
      }
      if (t == k) break;
    }
  }
  if (D == 0) M = 1;
  M2 = n;
  if (n != cap) die("internal: monomial count");
  if (M > MMAX) die("too many monomials (max 64 of degree <= D)");
  PIDX = malloc(sizeof(int) * (size_t)M * (size_t)M);
  for (int i = 0; i < M; i++)
    for (int j = 0; j < M; j++) {
      int s[KMAX];
      for (int t = 0; t < k; t++) s[t] = MON[i][t] + MON[j][t];
      int f = -1;
      for (int q = 0; q < M2 && f < 0; q++) {
        int ok = 1;
        for (int t = 0; t < k; t++)
          if (MON[q][t] != s[t]) ok = 0;
        if (ok) f = q;
      }
      if (f < 0) die("internal: product monomial");
      PIDX[i * M + j] = f;
    }
  HNUM = malloc(sizeof(mpz_t) * (size_t)M2);
  HL = malloc(sizeof(mp_limb_t[LMAX]) * (size_t)M2);
  HN = malloc(sizeof(int) * (size_t)M2);
  FULL = malloc(sizeof(mpz_t) * (size_t)M2);
  FULLSET = malloc((size_t)M2);
  ACC = malloc(sizeof(A256) * (size_t)M2);
  AC2 = malloc(sizeof(U256[2]) * (size_t)M2);
  for (int q = 0; q < M2; q++) {
    mpz_init(HNUM[q]);
    mpz_init(FULL[q]);
  }
  tm_init(&MUL_R);
  tm_init(&CM_a);
  tm_init(&CM_b);
  tm_init(&WA);
  tm_init(&WB);
  CUR_K = k;
  CUR_D = D;
}
static void set_h(mpz_t *h) {
  HBIG = 0;
  for (int q = 0; q < M2; q++) {
    mpz_set_ui(HNUM[q], 1);
    for (int t = 0; t < K; t++)
      for (int r = 0; r < MON[q][t]; r++) mpz_mul(HNUM[q], HNUM[q], h[t]);
    if (mpz_sgn(HNUM[q]) < 0) HBIG = 1; /* negative h never happens; keep the exact mpz path then */
    size_t n = mpz_size(HNUM[q]);
    if (n > LMAX - 8) {
      HBIG = 1;
      HN[q] = 0;
    } else {
      HN[q] = (int)n;
      for (size_t i = 0; i < n; i++) HL[q][i] = mpz_getlimbn(HNUM[q], (mp_size_t)i);
    }
  }
  mpz_set_ui(RSUM, 0);
  for (int q = 1; q < M; q++) {
    mpz_cdiv_q_2exp(TA, HNUM[q], (mp_bitcnt_t)(SCB * MDEG[q]));
    mpz_add(RSUM, RSUM, TA);
    mpz_add_ui(RSUM, RSUM, 1);
  }
}
static int unit_idx(int t) {
  for (int q = 0; q < M; q++)
    if (MDEG[q] == 1 && MON[q][t] == 1) return q;
  die("internal: unit monomial");
  return -1;
}
static int UNIT[KMAX];


/* ---------------------------------------------------------------- second slopes */
static mpz_t SCV; /* SC = 2^80 */
typedef struct {
  char op;
  int a, b, var;
  mpz_t re, im;
} TNODE;
static TNODE *TN = NULL;
static int TNN = 0, TK = 0, TNU = 0, NJ = 0;
static int *JLV = NULL, *ENTV = NULL; /* ENTV[(q * n + c) * n + b] */
static TM *PRv = NULL, *PIv = NULL, *NPRv = NULL, *NPIv = NULL;
static unsigned char *NEGOK = NULL;
static int *VREF = NULL;
static mpz_t (*MREC)[8] = NULL;
static mpz_t *A0Rv = NULL, *A0Iv = NULL; /* [(q * m2 + a) * m2 + b] */
static mpz_t *YMv = NULL;                /* [a * m2 + c] */
static TM *YTv = NULL;
static mpz_t *ERv = NULL, *EIv = NULL;
static mpz_t KK, X1, X2, X3;
static int BOXOK = 0, CURG = -1;
static mpz_t *Bpc, *Bh, *BcR, *BcI, *BV, *BY, *BY1, *BrR, *BrI;

static char *LN2 = NULL;
static size_t LN2C = 0;
static char *ntok(char **p) {
  char *s = strtok_r(NULL, " \t\r\n", p);
  if (!s) die("short line");
  return s;
}
static void set_coef_si(TM *z, int i, long v) {
  mpz_set_si(TF, v);
  tm_set_coef(z, i, TF);
}
static void neg_of(int ii) {
  if (NEGOK[ii]) return;
  tm_neg(&NPRv[ii], &PRv[ii]);
  tm_neg(&NPIv[ii], &PIv[ii]);
  NEGOK[ii] = 1;
}
static void box_skeleton(int G) {
  int k = TK, n = TNU, N = k + n, m2 = 2 * n;
  build_tables(k, G);
  for (int t = 0; t < k; t++) UNIT[t] = unit_idx(t);
  set_h(Bh);
  mpz_add_ui(KK, RSUM, 1);
  NOERR = 1;
  for (int i = 0; i < TNN; i++) {
    TNODE *nd = &TN[i];
    TM *zr = &PRv[i], *zi = &PIv[i];
    VREF[i] = -1;
    NEGOK[i] = 0;
    switch (nd->op) {
      case 'C':
        tm_zero(zr);
        tm_zero(zi);
        tm_set_coef(zr, 0, nd->re);
        tm_set_coef(zi, 0, nd->im);
        break;
      case 'V': {
        int t = nd->var, withr = 1;
        if (t >= 2 * N) {
          t -= 2 * N;
          withr = 0;
        }
        if (t >= N) t -= N;
        tm_zero(zr);
        tm_zero(zi);
        if (t < k) {
          tm_set_coef(zr, 0, Bpc[t]);
          tm_set_coef(zr, UNIT[t], SCV);
        } else if (t < N) {
          int j = t - k;
          tm_set_coef(zr, 0, BcR[j]);
          tm_set_coef(zi, 0, BcI[j]);
          for (int s = 0; s < k; s++) {
            tm_set_coef(zr, UNIT[s], BV[j * k + s]);
            tm_set_coef(zi, UNIT[s], BV[(n + j) * k + s]);
          }
          if (withr) VREF[i] = j;
        }
        break;
      }
      case 'A':
        tm_add(zr, &PRv[nd->a], &PRv[nd->b]);
        tm_add(zi, &PIv[nd->a], &PIv[nd->b]);
        break;
      case 'S':
        tm_sub(zr, &PRv[nd->a], &PRv[nd->b]);
        tm_sub(zi, &PIv[nd->a], &PIv[nd->b]);
        break;
      case 'N':
        tm_neg(zr, &PRv[nd->a]);
        tm_neg(zi, &PIv[nd->a]);
        break;
      case 'J':
        tm_set(zr, &PRv[nd->a]);
        tm_neg(zi, &PIv[nd->a]);
        break;
      case 'M': {
        TM *ar = &PRv[nd->a], *ai = &PIv[nd->a], *br = &PRv[nd->b], *bi = &PIv[nd->b];
        tm_mul(&CM_a, ar, br);
        mpz_set(MREC[i][0], TA);
        tm_mul(&CM_b, ai, bi);
        mpz_set(MREC[i][1], TA);
        tm_sub(zr, &CM_a, &CM_b);
        tm_mul(&CM_a, ar, bi);
        mpz_set(MREC[i][2], TA);
        tm_mul(&CM_b, ai, br);
        mpz_set(MREC[i][3], TA);
        tm_add(zi, &CM_a, &CM_b);
        tm_mag_poly(MREC[i][4], ar);
        tm_mag_poly(MREC[i][5], ai);
        tm_mag_poly(MREC[i][6], br);
        tm_mag_poly(MREC[i][7], bi);
        break;
      }
      default:
        die("bad T node");
    }
    mpz_set_ui(zr->e, 0);
    mpz_set_ui(zi->e, 0);
  }
  /* Yt and Ymag (rows a < n only) */
  for (int a = 0; a < n; a++)
    for (int c = 0; c < m2; c++) {
      TM *y = &YTv[a * m2 + c];
      tm_zero(y);
      tm_set_coef(y, 0, BY[a * m2 + c]);
      for (int t = 0; t < k; t++) tm_set_coef(y, UNIT[t], BY1[(t * m2 + a) * m2 + c]);
      tm_mag_poly(YMv[a * m2 + c], y);
    }
  /* assembly */
  static TM acc, prod;
  static int accinit = 0;
  if (!accinit) {
    tm_init(&acc);
    tm_init(&prod);
    accinit = 1;
  }
  TM *dR[64], *dI[64];
  for (int q = 0; q < NJ; q++)
    for (int b = 0; b < m2; b++) {
      int bb = b % n;
      for (int c = 0; c < m2; c++) {
        int ii = ENTV[(q * n + (c % n)) * n + bb];
        if (c < n && b < n) {
          neg_of(ii);
          dR[c] = &PRv[ii];
          dI[c] = &NPIv[ii];
        } else if (c < n) {
          neg_of(ii);
          dR[c] = &NPIv[ii];
          dI[c] = &NPRv[ii];
        } else if (b < n) {
          dR[c] = &PIv[ii];
          dI[c] = &PRv[ii];
        } else {
          neg_of(ii);
          dR[c] = &PRv[ii];
          dI[c] = &NPIv[ii];
        }
      }
      (void)dI;
      /* rows a < n, R part only: A0R = mag(sum_c P(yt(a, c) dR_c)) + sum_c (hi_c + K) */
      for (int a = 0; a < n; a++) {
        tm_zero(&acc);
        mpz_set_ui(X1, 0);
        for (int c = 0; c < m2; c++) {
          tm_mul(&prod, &YTv[a * m2 + c], dR[c]);
          mpz_add(X1, X1, TA);
          mpz_add(X1, X1, KK);
          tm_add(&acc, &acc, &prod);
        }
        mpz_t *dst = &A0Rv[(q * m2 + a) * m2 + b];
        tm_mag_poly(*dst, &acc);
        mpz_add(*dst, *dst, X1);
      }
    }
  NOERR = 0;
}
/* selector of the derivative entry's remainder part: 0 = eR, 1 = eI of node ii, for (c, b) blocks */
static int sel_part(int c, int b, int isI) {
  int n = TNU;
  int R;
  if (c < n && b < n) R = 0;
  else if (c < n) R = 1;
  else if (b < n) R = 1;
  else R = 0;
  return isI ? 1 - R : R;
}
static void box_bounds(void) {
  int k = TK, n = TNU, N = k + n, m2 = 2 * n;
  for (int i = 0; i < TNN; i++) {
    TNODE *nd = &TN[i];
    switch (nd->op) {
      case 'C':
        mpz_set_ui(ERv[i], 0);
        mpz_set_ui(EIv[i], 0);
        break;
      case 'V':
        if (VREF[i] >= 0) {
          mpz_set(ERv[i], BrR[VREF[i]]);
          mpz_set(EIv[i], BrI[VREF[i]]);
        } else {
          mpz_set_ui(ERv[i], 0);
          mpz_set_ui(EIv[i], 0);
        }
        break;
      case 'A':
      case 'S':
        mpz_add(ERv[i], ERv[nd->a], ERv[nd->b]);
        mpz_add(EIv[i], EIv[nd->a], EIv[nd->b]);
        break;
      case 'N':
      case 'J':
        mpz_set(ERv[i], ERv[nd->a]);
        mpz_set(EIv[i], EIv[nd->a]);
        break;
      case 'M': {
        mpz_t *r = MREC[i];
        mpz_srcptr ezR = ERv[nd->a], ezI = EIv[nd->a], ewR = ERv[nd->b], ewI = EIv[nd->b];
        /* e1 = h1 + cdiv(mzR ewR + mwR ezR + ezR ewR, SC) + K */
        mpz_mul(X1, r[4], ewR); mpz_addmul(X1, r[6], ezR); mpz_addmul(X1, ezR, ewR); mpz_cdiv_q_2exp(X1, X1, SCB);
        mpz_add(X1, X1, r[0]); mpz_add(X1, X1, KK);
        /* e2 = h2 + cdiv(mzI ewI + mwI ezI + ezI ewI, SC) + K */
        mpz_mul(X2, r[5], ewI); mpz_addmul(X2, r[7], ezI); mpz_addmul(X2, ezI, ewI); mpz_cdiv_q_2exp(X2, X2, SCB);
        mpz_add(X2, X2, r[1]); mpz_add(X2, X2, KK);
        mpz_add(X3, X1, X2); /* eR (written after the im part uses the old values) */
        /* e3 = h3 + cdiv(mzR ewI + mwI ezR + ezR ewI, SC) + K */
        mpz_mul(X1, r[4], ewI); mpz_addmul(X1, r[7], ezR); mpz_addmul(X1, ezR, ewI); mpz_cdiv_q_2exp(X1, X1, SCB);
        mpz_add(X1, X1, r[2]); mpz_add(X1, X1, KK);
        /* e4 = h4 + cdiv(mzI ewR + mwR ezI + ezI ewR, SC) + K */
        mpz_mul(X2, r[5], ewR); mpz_addmul(X2, r[6], ezI); mpz_addmul(X2, ezI, ewR); mpz_cdiv_q_2exp(X2, X2, SCB);
        mpz_add(X2, X2, r[3]); mpz_add(X2, X2, KK);
        mpz_add(EIv[i], X1, X2);
        mpz_set(ERv[i], X3);
        break;
      }
      default:
        die("bad T node");
    }
  }
  static mpz_t *MI = NULL, *evR = NULL, *MAGR = NULL;
  if (!MI) {
    MI = malloc(sizeof(mpz_t) * (size_t)(n * m2));
    MAGR = malloc(sizeof(mpz_t) * (size_t)(n * m2));
    evR = malloc(sizeof(mpz_t) * (size_t)m2);
    for (int i = 0; i < n * m2; i++) { mpz_init(MI[i]); mpz_init(MAGR[i]); }
    for (int i = 0; i < m2; i++) mpz_init(evR[i]);
  }
  for (int i = 0; i < n * m2; i++) mpz_set_ui(MI[i], 0);
  for (int q = 0; q < NJ; q++) {
    int jj = JLV[q];
    int jx = jj < N ? jj - k : jj - N - k;
    /* magR(jj, a, b) = A0R + sum_c ceil(Ymag[a][c] e_selR(c, b) / SC) for a < n, all b */
    for (int b = 0; b < m2; b++) {
      int bb = b % n;
      for (int c = 0; c < m2; c++) {
        int ii = ENTV[(q * n + (c % n)) * n + bb];
        mpz_set(evR[c], sel_part(c, b, 0) ? EIv[ii] : ERv[ii]);
      }
      for (int a = 0; a < n; a++) {
        mpz_set(X1, A0Rv[(q * m2 + a) * m2 + b]);
        for (int c = 0; c < m2; c++) {
          mpz_mul(X3, YMv[a * m2 + c], evR[c]);
          mpz_cdiv_q_2exp(X3, X3, SCB);
          mpz_add(X1, X1, X3);
        }
        mpz_set(MAGR[a * m2 + b], X1);
      }
    }
    /* increments ceil((magR(a, b) rR_jx + magR(a, pair(b)) rI_jx) / SC), rows a < n */
    for (int a = 0; a < n; a++)
      for (int b = 0; b < m2; b++) {
        int pb = b < n ? b + n : b - n;
        mpz_mul(X3, MAGR[a * m2 + b], BrR[jx]);
        mpz_addmul(X3, MAGR[a * m2 + pb], BrI[jx]);
        mpz_cdiv_q_2exp(X3, X3, SCB);
        mpz_add(MI[a * m2 + b], MI[a * m2 + b], X3);
      }
  }
  fputs("MI", stdout);
  for (int i = 0; i < n * m2; i++) {
    fputc(' ', stdout);
    mpz_out_str(stdout, 10, MI[i]);
  }
  fputc('\n', stdout);
  fflush(stdout);
}

int main(void) {
  if (GMP_NUMB_BITS != 64) die("needs 64-bit limbs");
  mpz_init(RSUM); mpz_init(TA); mpz_init(TB); mpz_init(TC); mpz_init(TD); mpz_init(TE); mpz_init(TF); mpz_init(TG); mpz_init(TH);
  mpz_init(KK); mpz_init(X1); mpz_init(X2); mpz_init(X3);
  mpz_init_set_ui(SCV, 1);
  mpz_mul_2exp(SCV, SCV, SCB);
  int have_dag = 0, have_tinfo = 0, have_jl = 0, ready = 0;
  while (getline(&LN2, &LN2C, stdin) >= 0) {
    char *p;
    char *tok = strtok_r(LN2, " \t\r\n", &p);
    if (!tok) continue;
    if (!strcmp(tok, "Q")) break;
    if (!strcmp(tok, "DAG")) {
      int nn = atoi(ntok(&p));
      if (nn <= 0 || have_dag) die("bad DAG");
      TN = calloc((size_t)nn, sizeof(TNODE));
      TNN = nn;
      for (int i = 0; i < nn; i++) {
        if (getline(&LN2, &LN2C, stdin) < 0) die("eof node");
        char *q;
        char *t = strtok_r(LN2, " \t\r\n", &q);
        if (!t) die("empty node");
        TNODE *nd = &TN[i];
        nd->op = t[0];
        nd->a = nd->b = nd->var = -1;
        mpz_init(nd->re);
        mpz_init(nd->im);
        switch (nd->op) {
          case 'C':
            if (mpz_set_str(nd->re, ntok(&q), 10) || mpz_set_str(nd->im, ntok(&q), 10)) die("bad cst");
            break;
          case 'V':
            nd->var = atoi(ntok(&q));
            break;
          case 'N':
          case 'J':
            nd->a = atoi(ntok(&q));
            break;
          case 'A':
          case 'S':
          case 'M':
            nd->a = atoi(ntok(&q));
            nd->b = atoi(ntok(&q));
            break;
          default:
            die("unknown node op");
        }
        if (nd->op != 'C' && nd->op != 'V' && (nd->a < 0 || nd->a >= i || nd->b >= i)) die("node child out of order");
      }
      have_dag = 1;
      continue;
    }
    if (!strcmp(tok, "TINFO")) {
      TK = atoi(ntok(&p));
      TNU = atoi(ntok(&p));
      if (TK < 1 || TK > KMAX || TNU < 1 || TNU > 32) die("bad TINFO");
      NJ = 2 * TNU;
      have_tinfo = 1;
      continue;
    }
    if (!strcmp(tok, "JL")) {
      if (!have_tinfo) die("JL before TINFO");
      JLV = malloc(sizeof(int) * (size_t)NJ);
      for (int q = 0; q < NJ; q++) JLV[q] = atoi(ntok(&p));
      have_jl = 1;
      continue;
    }
    if (!strcmp(tok, "ENT")) {
      if (!have_jl || !have_dag) die("ENT before JL / DAG");
      int cnt = NJ * TNU * TNU;
      ENTV = malloc(sizeof(int) * (size_t)cnt);
      for (int i = 0; i < cnt; i++) {
        ENTV[i] = atoi(ntok(&p));
        if (ENTV[i] < 0 || ENTV[i] >= TNN) die("bad ENT index");
      }
      ready = 1;
      fprintf(stdout, "READY\n");
      fflush(stdout);
      continue;
    }
    if (!strcmp(tok, "BOX")) {
      if (!ready) die("BOX before READY");
      int G = atoi(ntok(&p));
      int k = TK, n = TNU, m2 = 2 * n;
      if (CURG >= 0 && G != CURG) die("G changed (one G per process)");
      static int alloc = 0;
      if (!alloc) {
        build_tables(k, G);
        Bpc = malloc(sizeof(mpz_t) * (size_t)k); Bh = malloc(sizeof(mpz_t) * (size_t)k);
        BcR = malloc(sizeof(mpz_t) * (size_t)n); BcI = malloc(sizeof(mpz_t) * (size_t)n);
        BV = malloc(sizeof(mpz_t) * (size_t)(m2 * k)); BY = malloc(sizeof(mpz_t) * (size_t)(m2 * m2));
        BY1 = malloc(sizeof(mpz_t) * (size_t)(k * m2 * m2)); BrR = malloc(sizeof(mpz_t) * (size_t)n); BrI = malloc(sizeof(mpz_t) * (size_t)n);
        for (int i = 0; i < k; i++) { mpz_init(Bpc[i]); mpz_init(Bh[i]); }
        for (int i = 0; i < n; i++) { mpz_init(BcR[i]); mpz_init(BcI[i]); mpz_init(BrR[i]); mpz_init(BrI[i]); }
        for (int i = 0; i < m2 * k; i++) mpz_init(BV[i]);
        for (int i = 0; i < m2 * m2; i++) mpz_init(BY[i]);
        for (int i = 0; i < k * m2 * m2; i++) mpz_init(BY1[i]);
        PRv = malloc(sizeof(TM) * (size_t)TNN); PIv = malloc(sizeof(TM) * (size_t)TNN);
        NPRv = malloc(sizeof(TM) * (size_t)TNN); NPIv = malloc(sizeof(TM) * (size_t)TNN);
        for (int i = 0; i < TNN; i++) { tm_init(&PRv[i]); tm_init(&PIv[i]); tm_init(&NPRv[i]); tm_init(&NPIv[i]); }
        NEGOK = calloc((size_t)TNN, 1);
        VREF = malloc(sizeof(int) * (size_t)TNN);
        MREC = malloc(sizeof(mpz_t[8]) * (size_t)TNN);
        for (int i = 0; i < TNN; i++) for (int q = 0; q < 8; q++) mpz_init(MREC[i][q]);
        A0Rv = malloc(sizeof(mpz_t) * (size_t)(NJ * m2 * m2));
        for (int i = 0; i < NJ * m2 * m2; i++) mpz_init(A0Rv[i]);
        YMv = malloc(sizeof(mpz_t) * (size_t)(m2 * m2));
        YTv = malloc(sizeof(TM) * (size_t)(m2 * m2));
        for (int i = 0; i < m2 * m2; i++) { mpz_init(YMv[i]); tm_init(&YTv[i]); }
        ERv = malloc(sizeof(mpz_t) * (size_t)TNN); EIv = malloc(sizeof(mpz_t) * (size_t)TNN);
        for (int i = 0; i < TNN; i++) { mpz_init(ERv[i]); mpz_init(EIv[i]); }
        alloc = 1;
        CURG = G;
      }
#define RDZ(z) do { if (mpz_set_str((z), ntok(&p), 10)) die("bad number"); } while (0)
      for (int i = 0; i < k; i++) RDZ(Bpc[i]);
      for (int i = 0; i < k; i++) RDZ(Bh[i]);
      for (int i = 0; i < n; i++) RDZ(BcR[i]);
      for (int i = 0; i < n; i++) RDZ(BcI[i]);
      for (int i = 0; i < m2 * k; i++) RDZ(BV[i]);
      for (int i = 0; i < m2 * m2; i++) RDZ(BY[i]);
      for (int i = 0; i < k * m2 * m2; i++) RDZ(BY1[i]);
      box_skeleton(G);
      BOXOK = 1;
      fputs("BOXOK\n", stdout);
      fflush(stdout);
      continue;
    }
    if (!strcmp(tok, "BND")) {
      if (!BOXOK) die("BND before BOX");
      for (int i = 0; i < TNU; i++) RDZ(BrR[i]);
      for (int i = 0; i < TNU; i++) RDZ(BrI[i]);
      box_bounds();
      continue;
    }
    die("unknown command");
  }
  return 0;
}
