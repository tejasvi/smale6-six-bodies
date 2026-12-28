/* radius_helper.c: bounds of the Krawczyk operator over a box, whole numbers only.
   A quantity is a polynomial of degree at most D in the k deviations q of the parameters from the centre of the box, with whole coefficients (scale SC = 2^80), and one
   error e, a whole number.  Sums work coefficient by coefficient and add the errors.  A product is multiplied out exactly; coefficients of degree at most D are divided by SC
   and rounded down, those of higher degree go into the error, cdiv(cdiv(|c|, SC) h^m, SC^|m|) each (cdiv = quotient rounded up, h = half widths of the box); the errors of the
   factors give cdiv(mag_a e_b + mag_b e_a + e_a e_b, SC), and 1 + rsum pays for the roundings, rsum = sum over 1 <= |m| <= D of cdiv(h^m, SC^|m|) + 1.
   mag = sum of cdiv(|c| h^m, SC^|m|) over all monomials, plus e.
   Coefficients below 2^120 are kept in 128-bit numbers and multiplied in 256-bit sums; larger ones go to GMP.
   This program evaluates the six equations F and their slopes S on a box and gives, for the real system of 2n rows,
     YF[a] = mag(sum_c Y(a, c) F[c])        MM[a][b] = mag(delta_ab SC - sum_c Y(a, c) S[c][b])
   where Y(a, c) = Y0 + sum_t Y1_t q_t.  A call that repeats the numbers of the last one except the radii only works out the errors again.
   It reads from stdin and answers on stdout:
     'DAG F nn' / 'DAG S nn' + nn lines ('C re im' | 'V t' | 'N a' | 'J a' | 'A a b' | 'S a b' | 'M a b': constant, variable, minus, conjugate, sum, difference, product)
     'ROOTF r_0 .. r_{n-1}'   'ROOTS r_00 .. r_{n-1 n-1}' (row by row)     -> 'READY'   (after ROOTS)
     'PARTS deg k n pc(k) h(k) cR(n) cI(n) V(2n k) Y(2n 2n) Y1(k 2n 2n) rR(n) rI(n)' (decimal)      -> 'YF ..' and 'MM ..'
     'QUIT'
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

/* ---------------------------------------------------------------- DAGs */
typedef struct {
  char op;
  int a, b;
  mpz_t re, im;
  int nre, nim; /* 1 when re / im fit narrow */
  i128 vre, vim;
} NODE;
static NODE *DG[2];
static int NN[2];
static int *ROOTF, *ROOTS, NF, NS;
static CT *VAL[2];
static mpz_t (*SMR)[4] = NULL; /* recorded his of the slopes-DAG product nodes */

static char *LINE;
static size_t LCAP;
static char *nexttok(char **p) {
  char *s = strtok_r(NULL, " \t\r\n", p);
  if (!s) die("short line");
  return s;
}

static int PK, PN;
static mpz_t *Ppc, *Ph, *PcR, *PcI, *PV, *PY, *PY1, *PrR, *PrI;
static mpz_t SCV;
static void env_val(CT *z, int t, int withr) {
  int N = PK + PN;
  tm_zero(&z->re);
  tm_zero(&z->im);
  if (t < 0) return;
  if (t < PK) {
    tm_set_coef(&z->re, 0, Ppc[t]);
    tm_set_coef(&z->re, UNIT[t], SCV);
    return;
  }
  if (t < N) {
    int j = t - PK;
    tm_set_coef(&z->re, 0, PcR[j]);
    tm_set_coef(&z->im, 0, PcI[j]);
    for (int s = 0; s < PK; s++) {
      tm_set_coef(&z->re, UNIT[s], PV[j * PK + s]);
      tm_set_coef(&z->im, UNIT[s], PV[(PN + j) * PK + s]);
    }
    if (withr) {
      mpz_set(z->re.e, PrR[j]);
      mpz_set(z->im.e, PrI[j]);
    }
    return;
  }
}
static void cst_val(TM *z, const mpz_t v, int nar, i128 nv) {
  tm_zero(z);
  if (nar)
    z->cn[0] = nv;
  else
    tm_set_coef(z, 0, v);
}
static void eval_dag(int g, int envkind) {
  int N = PK + PN;
  for (int i = 0; i < NN[g]; i++) {
    NODE *nd = &DG[g][i];
    CT *z = &VAL[g][i];
    switch (nd->op) {
      case 'C':
        cst_val(&z->re, nd->re, nd->nre, nd->vre);
        cst_val(&z->im, nd->im, nd->nim, nd->vim);
        break;
      case 'V': {
        int t = nd->a;
        if (envkind == 0)
          env_val(z, t < N ? t : -1, 0);
        else {
          int u = t < N ? t : t - N;
          env_val(z, u < N ? u : -1, 1);
        }
        break;
      }
      case 'N':
        tm_neg(&z->re, &VAL[g][nd->a].re);
        tm_neg(&z->im, &VAL[g][nd->a].im);
        break;
      case 'J':
        tm_set(&z->re, &VAL[g][nd->a].re);
        tm_neg(&z->im, &VAL[g][nd->a].im);
        break;
      case 'A':
        tm_add(&z->re, &VAL[g][nd->a].re, &VAL[g][nd->b].re);
        tm_add(&z->im, &VAL[g][nd->a].im, &VAL[g][nd->b].im);
        break;
      case 'S':
        tm_sub(&z->re, &VAL[g][nd->a].re, &VAL[g][nd->b].re);
        tm_sub(&z->im, &VAL[g][nd->a].im, &VAL[g][nd->b].im);
        break;
      case 'M':
        if (g == 1 && SMR)
          ct_mul_rec(z, &VAL[g][nd->a], &VAL[g][nd->b], SMR[i]);
        else
          ct_mul(z, &VAL[g][nd->a], &VAL[g][nd->b]);
        break;
      default:
        die("bad node");
    }
  }
}
/* radius-only update of the slopes DAG: errors only (coefficients, poly mags and his from the last full call) */
static void eval_err_S(void) {
  int N = PK + PN;
  for (int i = 0; i < NN[1]; i++) {
    NODE *nd = &DG[1][i];
    CT *z = &VAL[1][i];
    switch (nd->op) {
      case 'C':
        mpz_set_ui(z->re.e, 0);
        mpz_set_ui(z->im.e, 0);
        break;
      case 'V': {
        int t = nd->a;
        int u = t < N ? t : t - N;
        int v = u < N ? u : -1;
        if (v >= PK && v < N) {
          int j = v - PK;
          mpz_set(z->re.e, PrR[j]);
          mpz_set(z->im.e, PrI[j]);
        } else {
          mpz_set_ui(z->re.e, 0);
          mpz_set_ui(z->im.e, 0);
        }
        break;
      }
      case 'N':
      case 'J':
        mpz_set(z->re.e, VAL[1][nd->a].re.e);
        mpz_set(z->im.e, VAL[1][nd->a].im.e);
        break;
      case 'A':
      case 'S':
        mpz_add(z->re.e, VAL[1][nd->a].re.e, VAL[1][nd->b].re.e);
        mpz_add(z->im.e, VAL[1][nd->a].im.e, VAL[1][nd->b].im.e);
        break;
      case 'M': {
        CT *x = &VAL[1][nd->a], *y = &VAL[1][nd->b];
        mul_err_cached(TG, SMR[i][0], &x->re, &y->re);
        mul_err_cached(TH, SMR[i][1], &x->im, &y->im);
        mpz_add(z->re.e, TG, TH);
        mul_err_cached(TG, SMR[i][2], &x->re, &y->im);
        mul_err_cached(TH, SMR[i][3], &x->im, &y->re);
        mpz_add(z->im.e, TG, TH);
        break;
      }
      default:
        die("bad node");
    }
  }
}

static void read_dag(int g, int nn) {
  DG[g] = malloc(sizeof(NODE) * (size_t)(nn > 0 ? nn : 1));
  NN[g] = nn;
  for (int i = 0; i < nn; i++) {
    if (getline(&LINE, &LCAP, stdin) < 0) die("eof node");
    char *p;
    char *t = strtok_r(LINE, " \t\r\n", &p);
    if (!t) die("empty node");
    NODE *nd = &DG[g][i];
    nd->op = t[0];
    nd->a = nd->b = -1;
    mpz_init(nd->re);
    mpz_init(nd->im);
    nd->nre = nd->nim = 0;
    switch (nd->op) {
      case 'C':
        if (mpz_set_str(nd->re, nexttok(&p), 10) || mpz_set_str(nd->im, nexttok(&p), 10)) die("bad cst");
        nd->nre = mpz_get_narrow(nd->re, &nd->vre);
        nd->nim = mpz_get_narrow(nd->im, &nd->vim);
        break;
      case 'V':
        nd->a = atoi(nexttok(&p));
        break;
      case 'N':
      case 'J':
        nd->a = atoi(nexttok(&p));
        break;
      case 'A':
      case 'S':
      case 'M':
        nd->a = atoi(nexttok(&p));
        nd->b = atoi(nexttok(&p));
        break;
      default:
        die("unknown node op");
    }
    if (nd->op != 'C' && nd->op != 'V' && (nd->a < 0 || nd->a >= i || (nd->b >= i))) die("node child out of order");
  }
}

/* ---------------------------------------------------------------- output buffer for the cached YF line */
static char *YFB = NULL;
static size_t YFN = 0, YFC = 0;
static void yf_add(const char *s) {
  size_t l = strlen(s);
  if (YFN + l + 1 > YFC) {
    YFC = (YFN + l + 1) * 2 + 256;
    YFB = realloc(YFB, YFC);
  }
  memcpy(YFB + YFN, s, l + 1);
  YFN += l;
}

int main(void) {
  if (GMP_NUMB_BITS != 64) die("needs 64-bit limbs");
  mpz_init(RSUM); mpz_init(TA); mpz_init(TB); mpz_init(TC); mpz_init(TD); mpz_init(TE); mpz_init(TF); mpz_init(TG); mpz_init(TH);
  mpz_init_set_ui(SCV, 1);
  mpz_mul_2exp(SCV, SCV, SCB);
  int ready = 0;
  char *PREF = NULL;            /* the last FULL call's PARTS line up to the radii */
  size_t PREFN = 0, PREFC = 0;
  int HAVE_REC = 0;             /* the recorded state belongs to PREF */
  mpz_t *HI2 = NULL, *MYV = NULL, *MP2 = NULL;
  long nfull = 0, nrad = 0;
  while (getline(&LINE, &LCAP, stdin) >= 0) {
    /* radius-only detection on the raw line (before strtok writes into it) */
    int radonly = 0;
    size_t plen = 0;
    if (!strncmp(LINE, "PARTS ", 6)) {
      int d0, k0, n0;
      if (sscanf(LINE + 6, "%d %d %d", &d0, &k0, &n0) == 3 && n0 > 0) {
        size_t L = strlen(LINE);
        while (L > 0 && (LINE[L - 1] == '\n' || LINE[L - 1] == '\r' || LINE[L - 1] == ' ' || LINE[L - 1] == '\t')) L--;
        size_t pos = L;
        int cnt = 0;
        while (cnt < 2 * n0 && pos > 0) {
          while (pos > 0 && LINE[pos - 1] != ' ' && LINE[pos - 1] != '\t') pos--;
          cnt++;
          if (cnt < 2 * n0)
            while (pos > 0 && (LINE[pos - 1] == ' ' || LINE[pos - 1] == '\t')) pos--;
        }
        if (cnt == 2 * n0 && pos > 6) {
          plen = pos;
          radonly = HAVE_REC && plen == PREFN && !memcmp(LINE, PREF, plen);
          if (!radonly) {
            if (plen > PREFC) {
              PREFC = plen * 2;
              PREF = realloc(PREF, PREFC);
            }
            memcpy(PREF, LINE, plen);
            PREFN = plen;
            HAVE_REC = 0;
          }
        } else
          HAVE_REC = 0;
      }
    }
    char *p;
    char *tok = strtok_r(LINE, " \t\r\n", &p);
    if (!tok) continue;
    if (!strcmp(tok, "QUIT")) break;
    if (!strcmp(tok, "DAG")) {
      char *w = nexttok(&p);
      int g = w[0] == 'F' ? 0 : 1;
      read_dag(g, atoi(nexttok(&p)));
      HAVE_REC = 0;
      continue;
    }
    if (!strcmp(tok, "ROOTF")) {
      int cap = 64;
      ROOTF = malloc(sizeof(int) * (size_t)cap);
      NF = 0;
      char *s;
      while ((s = strtok_r(NULL, " \t\r\n", &p))) {
        if (NF == cap) ROOTF = realloc(ROOTF, sizeof(int) * (size_t)(cap *= 2));
        ROOTF[NF++] = atoi(s);
      }
      HAVE_REC = 0;
      continue;
    }
    if (!strcmp(tok, "ROOTS")) {
      int cap = 256;
      ROOTS = malloc(sizeof(int) * (size_t)cap);
      NS = 0;
      char *s;
      while ((s = strtok_r(NULL, " \t\r\n", &p))) {
        if (NS == cap) ROOTS = realloc(ROOTS, sizeof(int) * (size_t)(cap *= 2));
        ROOTS[NS++] = atoi(s);
      }
      ready = 1;
      HAVE_REC = 0;
      fprintf(stdout, "READY\n");
      fflush(stdout);
      continue;
    }
    if (!strcmp(tok, "STATS")) {
      fprintf(stdout, "STATS full %ld radius_only %ld\n", nfull, nrad);
      fflush(stdout);
      continue;
    }
    if (strcmp(tok, "PARTS")) die("unknown command");
    if (!ready) die("PARTS before the DAGs");
    int deg = atoi(nexttok(&p));
    int k = atoi(nexttok(&p));
    int n = atoi(nexttok(&p));
    if (NF != n || NS != n * n) die("roots do not match n");
    build_tables(k, deg);
    PK = k;
    PN = n;
    int m2 = 2 * n;
    static int alloc_done = 0;
    if (!alloc_done) {
      Ppc = malloc(sizeof(mpz_t) * (size_t)k); Ph = malloc(sizeof(mpz_t) * (size_t)k);
      PcR = malloc(sizeof(mpz_t) * (size_t)n); PcI = malloc(sizeof(mpz_t) * (size_t)n);
      PV = malloc(sizeof(mpz_t) * (size_t)(m2 * k)); PY = malloc(sizeof(mpz_t) * (size_t)(m2 * m2));
      PY1 = malloc(sizeof(mpz_t) * (size_t)(k * m2 * m2)); PrR = malloc(sizeof(mpz_t) * (size_t)n); PrI = malloc(sizeof(mpz_t) * (size_t)n);
      for (int i = 0; i < k; i++) { mpz_init(Ppc[i]); mpz_init(Ph[i]); }
      for (int i = 0; i < n; i++) { mpz_init(PcR[i]); mpz_init(PcI[i]); mpz_init(PrR[i]); mpz_init(PrI[i]); }
      for (int i = 0; i < m2 * k; i++) mpz_init(PV[i]);
      for (int i = 0; i < m2 * m2; i++) mpz_init(PY[i]);
      for (int i = 0; i < k * m2 * m2; i++) mpz_init(PY1[i]);
      for (int g = 0; g < 2; g++) {
        VAL[g] = malloc(sizeof(CT) * (size_t)(NN[g] > 0 ? NN[g] : 1));
        for (int i = 0; i < NN[g]; i++) ct_init(&VAL[g][i]);
      }
      SMR = malloc(sizeof(mpz_t[4]) * (size_t)(NN[1] > 0 ? NN[1] : 1));
      for (int i = 0; i < NN[1]; i++)
        for (int q = 0; q < 4; q++) mpz_init(SMR[i][q]);
      HI2 = malloc(sizeof(mpz_t) * (size_t)(m2 * m2 * m2));
      MYV = malloc(sizeof(mpz_t) * (size_t)(m2 * m2));
      MP2 = malloc(sizeof(mpz_t) * (size_t)(m2 * m2));
      for (int i = 0; i < m2 * m2 * m2; i++) mpz_init(HI2[i]);
      for (int i = 0; i < m2 * m2; i++) { mpz_init(MYV[i]); mpz_init(MP2[i]); }
      for (int t = 0; t < k; t++) UNIT[t] = unit_idx(t);
      alloc_done = 1;
    }
#define RD(z) do { if (mpz_set_str((z), nexttok(&p), 10)) die("bad number"); } while (0)
    int npre = k + k + n + n + m2 * k + m2 * m2 + k * m2 * m2;
    if (radonly) {
      for (int i = 0; i < npre; i++) (void)nexttok(&p);
    } else {
      for (int i = 0; i < k; i++) RD(Ppc[i]);
      for (int i = 0; i < k; i++) RD(Ph[i]);
      for (int i = 0; i < n; i++) RD(PcR[i]);
      for (int i = 0; i < n; i++) RD(PcI[i]);
      for (int i = 0; i < m2 * k; i++) RD(PV[i]);
      for (int i = 0; i < m2 * m2; i++) RD(PY[i]);
      for (int i = 0; i < k * m2 * m2; i++) RD(PY1[i]);
    }
    for (int i = 0; i < n; i++) RD(PrR[i]);
    for (int i = 0; i < n; i++) RD(PrI[i]);
    TM **Fr = malloc(sizeof(TM *) * (size_t)m2), **Sv = malloc(sizeof(TM *) * (size_t)(m2 * m2));
    TM **Sroot = malloc(sizeof(TM *) * (size_t)(m2 * m2));
    int *Sneg = malloc(sizeof(int) * (size_t)(m2 * m2));
    for (int c = 0; c < m2; c++) Fr[c] = c < n ? &VAL[0][ROOTF[c]].re : &VAL[0][ROOTF[c - n]].im;
    for (int a = 0; a < m2; a++)
      for (int b = 0; b < m2; b++) {
        int t = a * m2 + b;
        Sneg[t] = 0;
        if (a < n) {
          if (b < n)
            Sv[t] = &VAL[1][ROOTS[a * n + b]].re;
          else {
            Sv[t] = &VAL[1][ROOTS[a * n + (b - n)]].im;
            Sneg[t] = 1;
          }
        } else {
          if (b < n)
            Sv[t] = &VAL[1][ROOTS[(a - n) * n + b]].im;
          else
            Sv[t] = &VAL[1][ROOTS[(a - n) * n + (b - n)]].re;
        }
        Sroot[t] = Sv[t];
      }
    mpz_t mg;
    mpz_init(mg);
    if (radonly) {
      /* ---- radius-only call: slopes errors, cached YF, Mm from recorded his / mags */
      nrad++;
      eval_err_S();
      fputs(YFB, stdout);
      fputs("\nMM", stdout);
      for (int a = 0; a < m2; a++)
        for (int b = 0; b < m2; b++) {
          mpz_set_ui(TG, 0);
          for (int c = 0; c < m2; c++) {
            /* e(Y_ac * S_cb) = hi + cdiv(mag(Y_ac) e(S_cb), SC) + 1 + rsum   (Y has no error; -S keeps e(S)) */
            mpz_mul(TD, MYV[a * m2 + c], Sroot[c * m2 + b]->e);
            mpz_cdiv_q_2exp(TD, TD, SCB);
            mpz_add(TD, TD, HI2[(a * m2 + b) * m2 + c]);
            mpz_add_ui(TD, TD, 1);
            mpz_add(TD, TD, RSUM);
            mpz_add(TG, TG, TD);
          }
          mpz_add(mg, MP2[a * m2 + b], TG);
          fputc(' ', stdout);
          mpz_out_str(stdout, 10, mg);
        }
      fputc('\n', stdout);
      fflush(stdout);
    } else {
      /* ---- full call with recording */
      nfull++;
      set_h(Ph);
      eval_dag(0, 0);
      eval_dag(1, 1);
      static TM acc, prod;
      static TM *YT = NULL, *NSV = NULL;
      static int ytn = 0;
      if (!YT) {
        tm_init(&acc);
        tm_init(&prod);
        ytn = m2 * m2;
        YT = malloc(sizeof(TM) * (size_t)ytn);
        NSV = malloc(sizeof(TM) * (size_t)ytn);
        for (int t = 0; t < ytn; t++) {
          tm_init(&YT[t]);
          tm_init(&NSV[t]);
        }
      }
      if (ytn != m2 * m2) die("n changed between calls");
      for (int a = 0; a < m2; a++)
        for (int c = 0; c < m2; c++) {
          TM *y = &YT[a * m2 + c];
          tm_zero(y);
          tm_set_coef(y, 0, PY[a * m2 + c]);
          for (int t = 0; t < k; t++) tm_set_coef(y, UNIT[t], PY1[(t * m2 + a) * m2 + c]);
          tm_mag_poly(MYV[a * m2 + c], y);
        }
      for (int t = 0; t < m2 * m2; t++) {
        if (Sneg[t]) {
          tm_neg(&NSV[t], Sv[t]);
          Sv[t] = &NSV[t];
        }
      }
      YFN = 0;
      yf_add("YF");
      for (int a = 0; a < m2; a++) {
        tm_zero(&acc);
        for (int c = 0; c < m2; c++) {
          tm_mul(&prod, &YT[a * m2 + c], Fr[c]);
          tm_add(&acc, &acc, &prod);
        }
        tm_mag(mg, &acc);
        char *s = mpz_get_str(NULL, 10, mg);
        yf_add(" ");
        yf_add(s);
        free(s);
      }
      fputs(YFB, stdout);
      fputs("\nMM", stdout);
      for (int a = 0; a < m2; a++)
        for (int b = 0; b < m2; b++) {
          tm_zero(&acc);
          for (int c = 0; c < m2; c++) {
            tm_mul(&prod, &YT[a * m2 + c], Sv[c * m2 + b]);
            mpz_set(HI2[(a * m2 + b) * m2 + c], TA);
            tm_add(&acc, &acc, &prod);
          }
          tm_zero(&prod);
          if (a == b) tm_set_coef(&prod, 0, SCV);
          tm_sub(&prod, &prod, &acc);
          tm_mag_poly(MP2[a * m2 + b], &prod);
          tm_mag(mg, &prod);
          fputc(' ', stdout);
          mpz_out_str(stdout, 10, mg);
        }
      fputc('\n', stdout);
      fflush(stdout);
      HAVE_REC = plen > 0;
    }
    mpz_clear(mg);
    free(Fr); free(Sv); free(Sneg); free(Sroot);
  }
  return 0;
}
