/* taylor.c: a fixed calculation with complex Taylor forms of degree 2 in two or three parameters.
   A real form is (c, l0 l1 l2, q00 q01 q02 q11 q12 q22, e): the value is (c + sum l_t x_t + sum q_st x_s x_t) / 2^80 up to e / 2^80, the
   parameters x_t (times 2^80) lie between -h_t and h_t.  All numbers are whole; every step rounds as the checking program in Lean does it, what
   is lost goes into e.  So the results agree with that program digit by digit.
   Standard input:
     PROG id n      then n lines  'op z a b [re im]' with the places z, a, b of values:  + - * (two values)  n (minus)  j (conjugate)
                    k (constant re + i im)  i (inverse)  I (inverse, one term more of the series)  r (square root)
     RUN id k h0 h1 h2 n  then n times  place re(10 numbers and e) im(10 numbers and e): sets values, then carries out program id with
                          k parameters (2 or 3; for 2 the third has h2 = 0 and nothing depends on it)                                 -> OK or NO op
     GO id          carries out one more program on the values that are there                                                     -> OK or NO op
     GET n places   -> 22 numbers a place
   Compile:  gcc -O2 -o taylor taylor.c -lgmp */
#include <stdio.h>
#include <gmp.h>
#include <stdlib.h>
#include <string.h>

#define NV 4000
#define SB 80
typedef struct { mpz_t c, l[3], q[6], e; } TM;
typedef struct { TM re, im; } CT;
typedef struct { char op; int z, a, b; mpz_t re, im; } OP;
static const int PS[6] = {0, 0, 0, 1, 1, 2}, PT[6] = {0, 1, 2, 1, 2, 2};
static CT V[NV];
static OP *P[64];
static int NP[64];
static mpz_t H[3], HH[6], SLACK, ONE, W1, W2, W3, W4, W5, W6;

static void die(const char *s) {
  fprintf(stderr, "taylor: %s\n", s);
  exit(2);
}
static void tinit(TM *x) {
  mpz_init(x->c), mpz_init(x->e);
  for (int i = 0; i < 3; i++) mpz_init(x->l[i]);
  for (int i = 0; i < 6; i++) mpz_init(x->q[i]);
}
static void cinit(CT *x) { tinit(&x->re), tinit(&x->im); }
static void tset(TM *z, const TM *x) {
  mpz_set(z->c, x->c), mpz_set(z->e, x->e);
  for (int i = 0; i < 3; i++) mpz_set(z->l[i], x->l[i]);
  for (int i = 0; i < 6; i++) mpz_set(z->q[i], x->q[i]);
}
static void tconst(TM *z, const mpz_t v) {
  mpz_set(z->c, v), mpz_set_ui(z->e, 0);
  for (int i = 0; i < 3; i++) mpz_set_ui(z->l[i], 0);
  for (int i = 0; i < 6; i++) mpz_set_ui(z->q[i], 0);
}
static void tadd(TM *z, const TM *a, const TM *b) {
  mpz_add(z->c, a->c, b->c), mpz_add(z->e, a->e, b->e);
  for (int i = 0; i < 3; i++) mpz_add(z->l[i], a->l[i], b->l[i]);
  for (int i = 0; i < 6; i++) mpz_add(z->q[i], a->q[i], b->q[i]);
}
static void tsub(TM *z, const TM *a, const TM *b) {
  mpz_sub(z->c, a->c, b->c), mpz_add(z->e, a->e, b->e);
  for (int i = 0; i < 3; i++) mpz_sub(z->l[i], a->l[i], b->l[i]);
  for (int i = 0; i < 6; i++) mpz_sub(z->q[i], a->q[i], b->q[i]);
}
static void tneg(TM *z, const TM *a) {
  mpz_neg(z->c, a->c), mpz_set(z->e, a->e);
  for (int i = 0; i < 3; i++) mpz_neg(z->l[i], a->l[i]);
  for (int i = 0; i < 6; i++) mpz_neg(z->q[i], a->q[i]);
}
static void addabs(mpz_t z, const mpz_t x, const mpz_t h) { /* z += |x| h, h >= 0 */
  if (mpz_sgn(x) >= 0) mpz_addmul(z, x, h); else mpz_submul(z, x, h);
}
static void linmag(mpz_t z, const TM *a) {
  mpz_set_ui(z, 0);
  for (int i = 0; i < 3; i++) addabs(z, a->l[i], H[i]);
  mpz_cdiv_q_2exp(z, z, SB);
}
static void quadmag(mpz_t z, const TM *a) {
  mpz_set_ui(z, 0);
  for (int i = 0; i < 6; i++) addabs(z, a->q[i], HH[i]);
  mpz_cdiv_q_2exp(z, z, 2 * SB);
}
static void addmag(mpz_t z, const TM *a) { /* z += |c| + what the parameters and e add */
  linmag(W1, a), mpz_add(z, z, W1);
  quadmag(W1, a), mpz_add(z, z, W1);
  mpz_add(z, z, a->e);
  if (mpz_sgn(a->c) >= 0) mpz_add(z, z, a->c); else mpz_sub(z, z, a->c);
}
static void tmul(TM *z, const TM *a, const TM *b) { /* z is neither a nor b */
  mpz_mul(z->c, a->c, b->c), mpz_fdiv_q_2exp(z->c, z->c, SB);
  for (int t = 0; t < 3; t++) {
    mpz_mul(z->l[t], a->c, b->l[t]), mpz_addmul(z->l[t], b->c, a->l[t]);
    mpz_fdiv_q_2exp(z->l[t], z->l[t], SB);
  }
  for (int i = 0; i < 6; i++) {
    int s = PS[i], t = PT[i];
    mpz_mul(z->q[i], a->c, b->q[i]), mpz_addmul(z->q[i], b->c, a->q[i]), mpz_addmul(z->q[i], a->l[s], b->l[t]);
    if (s != t) mpz_addmul(z->q[i], a->l[t], b->l[s]);
    mpz_fdiv_q_2exp(z->q[i], z->q[i], SB);
  }
  linmag(W1, a), linmag(W2, b), quadmag(W3, a), quadmag(W4, b);
  mpz_mul(W5, W1, W2);
  mpz_add(W3, W3, W1), mpz_add(W3, W3, a->e), mpz_add(W4, W4, W2), mpz_add(W4, W4, b->e);
  mpz_mul(W6, W3, W4), mpz_sub(W6, W6, W5);
  addabs(W6, a->c, b->e), addabs(W6, b->c, a->e);
  mpz_cdiv_q_2exp(W6, W6, SB), mpz_add(z->e, W6, SLACK);
}
static TM M1, M2, M3, M4;
static void cmul(CT *z, const CT *a, const CT *b) {
  tmul(&M1, &a->re, &b->re), tmul(&M2, &a->im, &b->im), tmul(&M3, &a->re, &b->im), tmul(&M4, &a->im, &b->re);
  tsub(&z->re, &M1, &M2), tadd(&z->im, &M3, &M4);
}
static CT R1, R2, R3, R4, R5, UNIT;
static mpz_t A, B, D, RR, RI, RHO, X, Y;
static void rcen(mpz_t r, mpz_t i, const CT *z) { /* the inverse of the middle */
  mpz_mul(D, z->re.c, z->re.c), mpz_addmul(D, z->im.c, z->im.c);
  if (mpz_sgn(D) == 0) { mpz_set_ui(r, 0), mpz_set_ui(i, 0); return; }
  mpz_mul_2exp(r, z->re.c, 2 * SB), mpz_fdiv_q(r, r, D);
  mpz_mul_2exp(i, z->im.c, 2 * SB), mpz_neg(i, i), mpz_fdiv_q(i, i, D);
}
static int inverse(CT *z, const CT *x, int more) { /* R (1 + d) or R (1 + d + d^2) with d = 1 - x R, and the rest of the series */
  rcen(RR, RI, x);
  tconst(&R1.re, RR), tconst(&R1.im, RI);
  cmul(&R2, x, &R1);
  tsub(&R2.re, &UNIT.re, &R2.re), tsub(&R2.im, &UNIT.im, &R2.im);
  mpz_set_ui(RHO, 0), addmag(RHO, &R2.re), addmag(RHO, &R2.im);
  if (mpz_cmp(RHO, ONE) >= 0) return 0;
  if (more) {
    cmul(&R5, &R2, &R2);
    tadd(&R2.re, &UNIT.re, &R2.re), tadd(&R2.im, &UNIT.im, &R2.im);
    tadd(&R2.re, &R2.re, &R5.re), tadd(&R2.im, &R2.im, &R5.im);
  } else
    tadd(&R2.re, &UNIT.re, &R2.re), tadd(&R2.im, &UNIT.im, &R2.im);
  cmul(z, &R1, &R2);
  mpz_abs(X, RR), mpz_abs(Y, RI), mpz_add(X, X, Y), mpz_mul(X, X, RHO), mpz_mul(X, X, RHO);
  if (more) mpz_mul(X, X, RHO);
  mpz_sub(Y, ONE, RHO), mpz_mul_2exp(Y, Y, more ? 2 * SB : SB);
  mpz_cdiv_q(X, X, Y), mpz_add_ui(X, X, 1);
  mpz_add(z->re.e, z->re.e, X), mpz_add(z->im.e, z->im.e, X);
  return 1;
}
static int root(CT *z, const CT *x) { /* one step of Newton from the root of the middle */
  mpz_t rr, ri, n;
  mpz_init(rr), mpz_init(ri), mpz_init(n);
  mpz_mul(n, x->re.c, x->re.c), mpz_addmul(n, x->im.c, x->im.c), mpz_sqrt(n, n);
  mpz_add(rr, n, x->re.c), mpz_mul_2exp(rr, rr, SB), mpz_fdiv_q_2exp(rr, rr, 1), mpz_sqrt(rr, rr);
  mpz_sub(ri, n, x->re.c), mpz_mul_2exp(ri, ri, SB), mpz_fdiv_q_2exp(ri, ri, 1), mpz_sqrt(ri, ri);
  if (mpz_sgn(x->im.c) < 0) mpz_neg(ri, ri);
  mpz_abs(A, rr), mpz_abs(B, ri), mpz_add(A, A, B), mpz_fdiv_q_2exp(A, A, 1); /* half of |re| + |im| */
  int ok = mpz_sgn(A) > 0;
  if (ok) {
    CT r, q;
    cinit(&r), cinit(&q);
    mpz_mul_2exp(n, rr, 1), tconst(&R3.re, n), mpz_mul_2exp(n, ri, 1), tconst(&R3.im, n);
    ok = inverse(&q, &R3, 0);
    if (ok) {
      tconst(&r.re, rr), tconst(&r.im, ri);
      cmul(&R3, &r, &r), tsub(&R3.re, &x->re, &R3.re), tsub(&R3.im, &x->im, &R3.im);
      cmul(&R4, &R3, &q);
      mpz_set_ui(X, 0), addmag(X, &R3.re), addmag(X, &R3.im);
      mpz_mul(X, X, X), mpz_mul_2exp(X, X, 2 * SB), mpz_mul(Y, A, A), mpz_mul(Y, Y, A), mpz_mul_2exp(Y, Y, 1);
      mpz_cdiv_q(X, X, Y), mpz_add_ui(X, X, 1);
      tadd(&z->re, &r.re, &R4.re), tadd(&z->im, &r.im, &R4.im);
      mpz_add(z->re.e, z->re.e, X), mpz_add(z->im.e, z->im.e, X);
      linmag(X, &z->re), quadmag(Y, &z->re), mpz_add(X, X, Y), mpz_add(X, X, z->re.e);
      ok = mpz_cmp(X, z->re.c) < 0;
    }
  }
  mpz_clear(rr), mpz_clear(ri), mpz_clear(n);
  return ok;
}
static void go(int id) {
  static CT T;
  static int first = 1;
  if (first) cinit(&T), first = 0;
  for (int i = 0; i < NP[id]; i++) {
    OP *o = &P[id][i];
    CT *z = &V[o->z], *a = &V[o->a], *b = &V[o->b];
    switch (o->op) {
      case '+': tadd(&z->re, &a->re, &b->re), tadd(&z->im, &a->im, &b->im); break;
      case '-': tsub(&z->re, &a->re, &b->re), tsub(&z->im, &a->im, &b->im); break;
      case '*': cmul(&T, a, b), tset(&z->re, &T.re), tset(&z->im, &T.im); break;
      case 'n': tneg(&z->re, &a->re), tneg(&z->im, &a->im); break;
      case 'j': tset(&z->re, &a->re), tneg(&z->im, &a->im); break;
      case 'k': tconst(&z->re, o->re), tconst(&z->im, o->im); break;
      case 'i':
      case 'I':
      case 'r':
        if (!(o->op == 'r' ? root(&T, a) : inverse(&T, a, o->op == 'I'))) { printf("NO %d\n", i); return; }
        tset(&z->re, &T.re), tset(&z->im, &T.im);
        break;
      default: die("unknown operation");
    }
  }
  puts("OK");
}
static int num(void) {
  int x;
  if (scanf("%d", &x) != 1) die("a number is missing");
  return x;
}
static void big(mpz_t x) {
  if (mpz_inp_str(x, stdin, 10) == 0) die("a number is missing");
}
static void tread(TM *x) {
  big(x->c);
  for (int i = 0; i < 3; i++) big(x->l[i]);
  for (int i = 0; i < 6; i++) big(x->q[i]);
  big(x->e);
}
static void out(const mpz_t x) { putchar(' '), mpz_out_str(stdout, 10, x); }
static void tprint(const TM *x) {
  out(x->c);
  for (int i = 0; i < 3; i++) out(x->l[i]);
  for (int i = 0; i < 6; i++) out(x->q[i]);
  out(x->e);
}
int main(void) {
  char w[16];
  for (int i = 0; i < 3; i++) mpz_init(H[i]);
  for (int i = 0; i < 6; i++) mpz_init(HH[i]);
  mpz_inits(SLACK, ONE, W1, W2, W3, W4, W5, W6, A, B, D, RR, RI, RHO, X, Y, NULL);
  mpz_set_ui(ONE, 1), mpz_mul_2exp(ONE, ONE, SB);
  tinit(&M1), tinit(&M2), tinit(&M3), tinit(&M4);
  cinit(&R1), cinit(&R2), cinit(&R3), cinit(&R4), cinit(&R5), cinit(&UNIT);
  mpz_set(UNIT.re.c, ONE);
  for (int i = 0; i < NV; i++) cinit(&V[i]);
  while (scanf("%15s", w) == 1) {
    int id;
    if (!strcmp(w, "PROG")) {
      id = num(), NP[id] = num(), P[id] = calloc((size_t)NP[id] + 1, sizeof(OP));
      for (int i = 0; i < NP[id]; i++) {
        OP *o = &P[id][i];
        if (scanf(" %c", &o->op) != 1) die("an operation is missing");
        o->z = num(), o->a = num(), o->b = num();
        if (o->z >= NV || o->a >= NV || o->b >= NV) die("too many values");
        if (o->op == 'k') mpz_init(o->re), mpz_init(o->im), big(o->re), big(o->im);
      }
      puts("OK");
    } else if (!strcmp(w, "RUN")) {
      id = num();
      int k = num();
      for (int i = 0; i < 3; i++) big(H[i]);
      mpz_set_ui(SLACK, k == 2 ? 6 : 10); /* one for the product, one for each parameter and each pair of them */
      for (int i = 0; i < 3; i++) mpz_cdiv_q_2exp(W1, H[i], SB), mpz_add(SLACK, SLACK, W1);
      for (int i = 0; i < 6; i++) mpz_mul(HH[i], H[PS[i]], H[PT[i]]), mpz_cdiv_q_2exp(W1, HH[i], 2 * SB), mpz_add(SLACK, SLACK, W1);
      for (int n = num(); n > 0; n--) { int p = num(); tread(&V[p].re), tread(&V[p].im); }
      go(id);
    } else if (!strcmp(w, "GO"))
      go(num());
    else if (!strcmp(w, "GET")) {
      for (int n = num(); n > 0; n--) { int p = num(); tprint(&V[p].re), tprint(&V[p].im); }
      putchar('\n');
    } else
      die("unknown word");
    fflush(stdout);
  }
  return 0;
}
