 
 
 

typedef struct {
  char op;
  int a, b, kbig;
  long e;
  i128 kr128, ki128;
  mpz_t kz, kiz;
} KI;
typedef struct {
  char name[64];
  int n, cap;
  KI *ins;
} KPROGT;
#define NKPMAX 24
static KPROGT KPS[NKPMAX];
static int NKPS;
static KPROGT KP_FR, KP_K2;

static KPROGT *kprog_find(const char *name) {
  for (int i = 0; i < NKPS; i++)
    if (!strcmp(KPS[i].name, name)) return &KPS[i];
  return NULL;
}
static void kprog_reserve(KPROGT *P, int n) {
  if (n <= P->cap) return;
  P->ins = (KI *)realloc(P->ins, sizeof(KI) * (size_t)n);
  if (!P->ins) die("alloc kprog");
  for (int i = P->cap; i < n; i++) {
    mpz_init(P->ins[i].kz);
    mpz_init(P->ins[i].kiz);
  }
  P->cap = n;
}
static int KBAD;  
static void kins_parse_line(char *q, KI *I) {
  char *op = tok_next(&q);
  if (!op) die("KINS op");
  I->op = op[0];
  I->a = I->b = I->kbig = 0;
  I->e = 0;
  I->kr128 = I->ki128 = 0;
  mpz_set_ui(I->kz, 0);
  mpz_set_ui(I->kiz, 0);
  switch (I->op) {
    case 'v': I->a = (int)tok_long(&q); break;
    case 'c': tok_mpz(&q, I->kz); tok_mpz(&q, I->kiz); break;
    case 'a': case 's': case 'm': I->a = (int)tok_long(&q); I->b = (int)tok_long(&q); break;
    case 'n': case 'i': case 'r': case 'j': I->a = (int)tok_long(&q); break;
    case 'k':
      I->a = (int)tok_long(&q);
      tok_mpz(&q, I->kz);
      tok_mpz(&q, I->kiz);
      if (!mpz_to_i128(I->kz, &I->kr128, 100) || !mpz_to_i128(I->kiz, &I->ki128, 100)) {
        KBAD = 1;
        I->kbig = 1;
      }
      break;
    case 'p': I->a = (int)tok_long(&q); I->b = (int)tok_long(&q); break;
    case 'd': tok_mpz(&q, I->kz); tok_mpz(&q, I->kiz); I->e = tok_long(&q); break;
    default: die("KINS unknown op");
  }
}
static void kins_read(KPROGT *P, int n) {
  kprog_reserve(P, n + 1);
  P->n = n;
  for (int i = 0; i < n; i++) {
    if (!fgets(LINE, LINEMAX, stdin)) die("KINS body");
    kins_parse_line(LINE, &P->ins[i]);
  }
}
static void read_kprog(char *p) {
  char *nm = tok_next(&p);
  int n = (int)tok_long(&p);
  if (!nm || n < 0 || n > 200000) die("KPROG header");
  KPROGT *P = kprog_find(nm);
  if (!P) {
    if (NKPS >= NKPMAX) die("too many KPROGs");
    P = &KPS[NKPS++];
    memset(P, 0, sizeof *P);
    snprintf(P->name, sizeof P->name, "%s", nm);
  }
  KBAD = 0;
  kins_read(P, n);
  printf("KPROGOK %s%s\n", P->name, KBAD ? " KBAD" : "");
  fflush(stdout);
}

 
static mpz_t XZ1, XZ2, XZ3, XZ4, XZ5, XZE;
static void pcstD_z(PM *z, const mpz_t k, long e, const KIT *K) {
  if (e <= K->S) {
    mpz_mul_2exp(XZ1, k, (unsigned long)(K->S - e));
    pconst_z(z, XZ1, K);
  } else {
    mpz_mul_2exp(XZ1, k, (unsigned long)K->S);
    mpz_fdiv_q_2exp(XZ1, XZ1, (unsigned long)e);  
    pconst_z(z, XZ1, K);
    mpz_add_ui(z->e, z->e, 1);
  }
}
static void ccst_z(CT *z, const mpz_t kr, const mpz_t ki, const KIT *K) {
  mpz_mul_2exp(XZ2, kr, (unsigned long)K->S);
  pconst_z(&z->re, XZ2, K);
  mpz_mul_2exp(XZ2, ki, (unsigned long)K->S);
  pconst_z(&z->im, XZ2, K);
}

 
static CT RQzp, RQy, RQt1, RQt2, RQt3, RQd;
static CT SQs, SQr, SQzh, SQzp, SQy, SQt, SQc, SQd, SQu;
static int nsteps_of(const KIT *K) {
  int D = K->D;
  return D <= 1 ? 2 : (D <= 3 ? 3 : (D <= 7 ? 4 : (D <= 15 ? 5 : 6)));
}
static int cbits_c0(const CT *z) {  
  u128 a = absi(z->re.c[0]), b = absi(z->im.c[0]);
  return bitlen128(a <= b ? b : a);
}
static void magC(mpz_t out, const CT *x, const KIT *K) {  
  mag1(XZ5, &x->re, K->nm);
  mag1(out, &x->im, K->nm);
  mpz_add(out, out, XZ5);
}
static void recip_seed(CT *s, const CT *z, const KIT *K) {
  i128 a = z->re.c[0], b = z->im.c[0];
  mpz_set_i128(XZ3, a);
  mpz_set_i128(XZ4, b);
  mpz_mul(XZ1, XZ3, XZ3);
  mpz_addmul(XZ1, XZ4, XZ4);  
  if (mpz_sgn(XZ1) == 0) {
    ct_zero(s, K->nm);
    return;
  }
  mpz_abs(XZ2, XZ3);
  mpz_mul_2exp(XZ2, XZ2, (unsigned long)(2 * K->S));
  mpz_fdiv_q(XZ2, XZ2, XZ1);
  if (a < 0) mpz_neg(XZ2, XZ2);  
  pconst_z(&s->re, XZ2, K);
  mpz_abs(XZ2, XZ4);
  mpz_mul_2exp(XZ2, XZ2, (unsigned long)(2 * K->S));
  mpz_fdiv_q(XZ2, XZ2, XZ1);
  if (!(b < 0)) mpz_neg(XZ2, XZ2);  
  pconst_z(&s->im, XZ2, K);
}
static void recip_iter(CT *y, const CT *z, int n, const KIT *K) {  
  for (int it = 0; it < n; it++) {
    cmul(&RQt1, z, y, K, 0);
    ccst(&RQt2, 2, 0, K);
    csub(&RQt3, &RQt2, &RQt1, K);
    cmul(&RQt1, y, &RQt3, K, 0);
    ct_set(y, &RQt1, K->nm);
  }
}
static void recip_y(CT *y, const CT *z, const KIT *K) {
  int k = (K->S - 1) - cbits_c0(z);  
  if (k < 0) k = 0;
  if (k == 0) {
    recip_seed(y, z, K);
    recip_iter(y, z, nsteps_of(K), K);
    return;
  }
  ckmul(&RQzp, z, ((i128)1) << k, 0, K);
  recip_seed(y, &RQzp, K);
  recip_iter(y, &RQzp, nsteps_of(K), K);
  ckmul(&RQt2, y, ((i128)1) << k, 0, K);
  ct_set(y, &RQt2, K->nm);
}
static int crecip_ok(CT *out, const CT *z, const KIT *K) {
  recip_y(&RQy, z, K);
  cmul(&RQt1, z, &RQy, K, 1);  
  ccst(&RQt2, 1, 0, K);
  csub(&RQd, &RQt2, &RQt1, K);
  magC(XZE, &RQd, K);  
  mpz_set_ui(XZ3, 1);
  mpz_mul_2exp(XZ3, XZ3, (unsigned long)K->S);  
  int ok = mpz_cmp(XZE, XZ3) < 0;
  magC(XZ4, &RQy, K);
  mpz_mul(XZ4, XZ4, XZE);  
  mpz_sub(XZ3, XZ3, XZE);  
  if (mpz_sgn(XZ3) > 0) {
    mpz_add(XZ4, XZ4, XZ3);
    mpz_sub_ui(XZ4, XZ4, 1);
    mpz_fdiv_q(XZE, XZ4, XZ3);  
  } else {
    mpz_set_ui(XZE, 0);
  }
  ct_set(out, &RQy, K->nm);
  caddErr(out, XZE, XZE);
  return ok;
}
static void sqrt_seed(CT *s, const CT *z, const KIT *K) {
  i128 a = z->re.c[0], b = z->im.c[0];
  mpz_set_u128(XZ1, absi(a));
  mpz_mul_2exp(XZ1, XZ1, (unsigned long)K->S);  
  mpz_set_u128(XZ2, absi(b));
  mpz_mul_2exp(XZ2, XZ2, (unsigned long)K->S);  
  mpz_mul(XZ3, XZ1, XZ1);
  mpz_addmul(XZ3, XZ2, XZ2);
  mpz_sqrt(XZ3, XZ3);  
  if (a < 0) {
    mpz_sub(XZ4, XZ3, XZ1);  
    if (mpz_sgn(XZ4) < 0) mpz_set_ui(XZ4, 0);
    mpz_add(XZ5, XZ3, XZ1);  
  } else {
    mpz_add(XZ4, XZ3, XZ1);  
    mpz_sub(XZ5, XZ3, XZ1);  
    if (mpz_sgn(XZ5) < 0) mpz_set_ui(XZ5, 0);
  }
  mpz_fdiv_q_2exp(XZ4, XZ4, 1);
  mpz_sqrt(XZ4, XZ4);
  pconst_z(&s->re, XZ4, K);
  mpz_fdiv_q_2exp(XZ5, XZ5, 1);
  mpz_sqrt(XZ5, XZ5);
  if (b < 0) mpz_neg(XZ5, XZ5);  
  pconst_z(&s->im, XZ5, K);
}
static void rsqrt_iter(CT *r, const CT *zh, int n, const KIT *K) {  
  for (int it = 0; it < n; it++) {
    cmul(&SQt, r, r, K, 0);
    cmul(&SQu, zh, &SQt, K, 0);
    ccstD(&SQc, 3, 0, 1, K);
    csub(&SQt, &SQc, &SQu, K);
    cmul(&SQu, r, &SQt, K, 0);
    ct_set(r, &SQu, K->nm);
  }
}
static void sqrt_y0(CT *y, const CT *z, const KIT *K) {  
  sqrt_seed(&SQs, z, K);
  recip_seed(&SQr, &SQs, K);
  ccstD(&SQc, 1, 0, 1, K);
  cmul(&SQzh, z, &SQc, K, 0);
  rsqrt_iter(&SQr, &SQzh, nsteps_of(K), K);
  cmul(y, z, &SQr, K, 0);
}
static void sqrt_y(CT *y, const CT *z, const KIT *K) {
  int k = (K->S - 2) - cbits_c0(z);  
  if (k < 0) k = 0;
  k >>= 1;
  if (k == 0) {
    sqrt_y0(y, z, K);
    return;
  }
  ckmul(&SQzp, z, ((i128)1) << (2 * k), 0, K);
  sqrt_y0(&SQd, &SQzp, K);
  ccstD(&SQc, 1, 0, k, K);
  cmul(y, &SQd, &SQc, K, 0);
}
static int csqrt_ok(CT *out, const CT *z, const KIT *K) {
  int nm = K->nm;
  sqrt_y(&SQy, z, K);
  mag1(XZ1, &SQy.re, nm);  
  mpz_set_i128(XZ2, SQy.re.c[0]);
  mpz_mul_2exp(XZ2, XZ2, 1);  
  int ok = mpz_cmp(XZ1, XZ2) < 0;  
  mpz_sub(XZ3, XZ2, XZ1);  
  if (mpz_sgn(XZ3) < 0) mpz_set_ui(XZ3, 0);  
  cmul(&SQt, &SQy, &SQy, K, 1);  
  csub(&SQd, z, &SQt, K);
  magC(XZ4, &SQd, K);
  mpz_mul_2exp(XZ4, XZ4, (unsigned long)K->S);
  if (mpz_sgn(XZ3) > 0) {
    mpz_add(XZ4, XZ4, XZ3);
    mpz_sub_ui(XZ4, XZ4, 1);
    mpz_fdiv_q(XZE, XZ4, XZ3);
  } else {
    mpz_set_ui(XZE, 0);
  }
  ct_set(out, &SQy, nm);
  caddErr(out, XZE, XZE);
  return ok;
}

 
static CT KPW1, KPW2;
static void kins_run(const KIT *K, const CT *env, int nenv, const KPROGT *P, CT *regs, int *flag, int *ffi, char *fft, int *ffa) {
  int nm = K->nm;
  *flag = 1;
  *ffi = -1;
  *fft = '-';
  *ffa = 0;
  for (int r = 0; r < P->n && !UNS; r++) {
    const KI *I = &P->ins[r];
    CT *z = &regs[r];
    int ok = 1;
#define KGET(i) (((i) >= 0 && (i) < r) ? &regs[(i)] : &ZERO_CT)
    switch (I->op) {
      case 'v':
        if (I->a >= 0 && I->a < nenv)
          ct_set(z, &env[I->a], nm);
        else
          ct_zero(z, nm);
        break;
      case 'c': ccst_z(z, I->kz, I->kiz, K); break;
      case 'a': cadd(z, KGET(I->a), KGET(I->b), K); break;
      case 's': csub(z, KGET(I->a), KGET(I->b), K); break;
      case 'm': cmul(z, KGET(I->a), KGET(I->b), K, 1); break;
      case 'n': cneg(z, KGET(I->a), nm); break;
      case 'k':
        if (I->kbig) {
          unsure("kins k scale >= 2^100");
          break;
        }
        ckmul(z, KGET(I->a), I->kr128, I->ki128, K);
        break;
      case 'p': {
        const CT *A = KGET(I->a);
        int m = I->b >= 2 ? I->b - 2 : 0;  
        ct_set(&KPW1, A, nm);
        for (int q = 0; q < m; q++) {
          cmul(&KPW2, &KPW1, A, K, 1);
          ct_set(&KPW1, &KPW2, nm);
        }
        cmul(z, &KPW1, A, K, 1);
        break;
      }
      case 'd':
        pcstD_z(&z->re, I->kz, I->e, K);
        pcstD_z(&z->im, I->kiz, I->e, K);
        break;
      case 'i': ok = crecip_ok(z, KGET(I->a), K); break;
      case 'r': ok = csqrt_ok(z, KGET(I->a), K); break;
      case 'j':
        ct_set(z, KGET(I->a), nm);
        pneg(&z->im, &z->im, nm);
        break;
      default: die("kins op");
    }
#undef KGET
    if (!ok) {
      if (*ffi < 0) {
        *ffi = r;
        *fft = I->op;
        *ffa = I->a;
      }
      *flag = 0;
    }
  }
}

 
static void hull_pm(mpz_t c, mpz_t r, const PM *x, const KIT *K) {
  int nm = K->nm;
  i128 c0 = x->c[0];
  mpz_set_i128(c, c0);
  u128 g = x->bd + absi(c0);
  if (guardW(bitlen128(g), K)) {  
    mpz_set_u128(r, l1(x, nm) - absi(c0));
    mpz_add(r, r, x->e);
  } else {  
    mag1(r, x, nm);
    mpz_set_u128(XZ5, absi(c0));
    mpz_add(r, r, XZ5);
  }
}
static mpz_t HC0, HC1, HR0, HR1;
static void put_hull(const CT *z, const KIT *K) {
  hull_pm(HC0, HR0, &z->re, K);
  hull_pm(HC1, HR1, &z->im, K);
  put_mpz(stdout, HC0);
  putchar(' ');
  put_mpz(stdout, HC1);
  putchar(' ');
  put_mpz(stdout, HR0);
  putchar(' ');
  put_mpz(stdout, HR1);
}

 
#define NBANK 8
typedef struct {
  int used, hid, n, cap, zcap, wide;
  long age;
  KIT K;
  CT *regs;
  CZ *zregs;
} BANKT;
static BANKT BANKS[NBANK];
static long BANKAGE;
static BANKT *bank_find(int hid) {
  for (int i = 0; i < NBANK; i++)
    if (BANKS[i].used && BANKS[i].hid == hid) {
      BANKS[i].age = ++BANKAGE;  
      return &BANKS[i];
    }
  return NULL;
}
static BANKT *bank_take(int hid, int n, int wide) {
  BANKT *B = NULL;
  for (int i = 0; i < NBANK; i++)
    if (BANKS[i].used && BANKS[i].hid == hid) B = &BANKS[i];
  if (!B)
    for (int i = 0; i < NBANK; i++)
      if (!BANKS[i].used) {
        B = &BANKS[i];
        break;
      }
  if (!B) {  
    B = &BANKS[0];
    for (int i = 1; i < NBANK; i++)
      if (BANKS[i].age < B->age) B = &BANKS[i];
  }
  if (wide) {
    if (n > B->zcap) {
      B->zregs = (CZ *)realloc(B->zregs, sizeof(CZ) * (size_t)n);
      if (!B->zregs) die("alloc zbank");
      for (int i = B->zcap; i < n; i++) cz_init(&B->zregs[i]);
      B->zcap = n;
    }
  } else if (n > B->cap) {
    B->regs = (CT *)realloc(B->regs, sizeof(CT) * (size_t)n);
    if (!B->regs) die("alloc bank");
    for (int i = B->cap; i < n; i++) ct_init(&B->regs[i]);
    B->cap = n;
  }
  B->used = 1;
  B->wide = wide;
  B->hid = hid;
  B->n = n;
  B->age = ++BANKAGE;
  return B;
}
static CT *grow_cts(CT *a, int *cap, int n) {
  if (n <= *cap) return a;
  a = (CT *)realloc(a, sizeof(CT) * (size_t)n);
  if (!a) die("alloc cts");
  for (int i = *cap; i < n; i++) ct_init(&a[i]);
  *cap = n;
  return a;
}
static CZ *grow_czs(CZ *a, int *cap, int n) {
  if (n <= *cap) return a;
  a = (CZ *)realloc(a, sizeof(CZ) * (size_t)n);
  if (!a) die("alloc czs");
  for (int i = *cap; i < n; i++) cz_init(&a[i]);
  *cap = n;
  return a;
}
static int *grow_ints(int *a, int *cap, int n) {
  if (n <= *cap) return a;
  a = (int *)realloc(a, sizeof(int) * (size_t)(n + 1));
  if (!a) die("alloc ints");
  *cap = n;
  return a;
}
static void read_int_line(int *dst, int n) {
  if (!fgets(LINE, LINEMAX, stdin)) die("int line");
  char *q = LINE;
  for (int i = 0; i < n; i++) dst[i] = (int)tok_long(&q);
}
 
static int newton_x(void) {
  const KIT *K0 = &KS[0];
  for (int i = 1; i <= Kcd; i++) {
    const KIT *K = &KS[i], *Kp = &KS[i - 1];
    for (int a = 0; a < NU; a++) ccast(&XT[a], Kp, K, &XC[a]);
    parenv(ENV, K, Kk, PC, HH);
    for (int a = 0; a < NU; a++) ct_set(&ENV[Kk + a], &XT[a], K->nm);
    tvalues(K, 1, ENV, Kk + NU, PR_ROWS, REG);
    for (int a = 0; a < NU; a++) {
      int o = PR_ROWS->out[a];
      if (o >= 0 && o < PR_ROWS->n)
        ct_set(&FV[a], &REG[o], K->nm);
      else
        ct_zero(&FV[a], K->nm);
    }
    for (int a = 0; a < NU; a++) {
      CT *acc = &TP3;
      ct_zero(acc, K->nm);
      for (int j = 0; j < NU; j++) {
        ccast(&TP2, K0, K, &Y0C[a * NU + j]);
        cmul(&TP1, &TP2, &FV[j], K, 0);
        cadd(acc, acc, &TP1, K);
      }
      csub(&XC[a], &XT[a], acc, K);
    }
    if (UNS) return 0;
  }
  return 1;
}
static void chain_reply_bad(const char *st, const char *why) {
  printf("ST %s %s\nEND\n", st, why);
  fflush(stdout);
}

 
static mpz_t WZ1, WZ2, WZ3, WZ4, WZ5, WZE, WZT, WZK, WZ0;
static CZ WQzp, WQy, WQt1, WQt2, WQt3, WQd;
static CZ WSs, WSr, WSzh, WSzp, WSy, WSt, WSc, WSd, WSu;
static CZ WKP1, WKP2, CHW_KM, CHW_CST, WTN;
static int wext_ready;
static void wext_init(void) {
  if (wext_ready) return;
  wext_ready = 1;
  wnode_init();
  CZ *czs[] = {&WQzp, &WQy, &WQt1, &WQt2, &WQt3, &WQd, &WSs, &WSr, &WSzh, &WSzp, &WSy, &WSt, &WSc, &WSd, &WSu, &WKP1, &WKP2, &CHW_KM,
               &CHW_CST, &WTN};
  for (size_t i = 0; i < sizeof czs / sizeof czs[0]; i++) cz_init(czs[i]);
}
static void pz_cstD_z(PZ *z, const mpz_t k, long e, const KIT *K) {
  if (e <= K->S) {
    mpz_mul_2exp(WZ1, k, (unsigned long)(K->S - e));
    pz_const(z, WZ1, K);
  } else {
    mpz_mul_2exp(WZ1, k, (unsigned long)K->S);
    mpz_fdiv_q_2exp(WZ1, WZ1, (unsigned long)e);
    pz_const(z, WZ1, K);
    mpz_add_ui(z->e, z->e, 1);
  }
}
static void cz_cst_z(CZ *z, const mpz_t kr, const mpz_t ki, const KIT *K) {
  mpz_mul_2exp(WZ2, kr, (unsigned long)K->S);
  pz_const(&z->re, WZ2, K);
  mpz_mul_2exp(WZ2, ki, (unsigned long)K->S);
  pz_const(&z->im, WZ2, K);
}
static int znbits(const mpz_t v) { return mpz_sgn(v) == 0 ? 0 : (int)mpz_sizeinbase(v, 2); }  
static int zcbits_c0(const CZ *z) {
  mpz_abs(WZ1, z->re.c[0]);
  mpz_abs(WZ2, z->im.c[0]);
  return znbits(mpz_cmp(WZ1, WZ2) <= 0 ? WZ2 : WZ1);
}
static void zmagC(mpz_t out, const CZ *x, const KIT *K) {
  pz_mag1(WZT, &x->re, K->nm);
  pz_mag1(out, &x->im, K->nm);
  mpz_add(out, out, WZT);
}
static void recip_seed_w(CZ *s, const CZ *z, const KIT *K) {
  mpz_mul(WZ1, z->re.c[0], z->re.c[0]);
  mpz_addmul(WZ1, z->im.c[0], z->im.c[0]);
  if (mpz_sgn(WZ1) == 0) {
    cz_zero(s, K->nm);
    return;
  }
  int aneg = mpz_sgn(z->re.c[0]) < 0, bneg = mpz_sgn(z->im.c[0]) < 0;
  mpz_abs(WZ2, z->re.c[0]);
  mpz_mul_2exp(WZ2, WZ2, (unsigned long)(2 * K->S));
  mpz_fdiv_q(WZ2, WZ2, WZ1);
  if (aneg) mpz_neg(WZ2, WZ2);
  pz_const(&s->re, WZ2, K);
  mpz_abs(WZ2, z->im.c[0]);
  mpz_mul_2exp(WZ2, WZ2, (unsigned long)(2 * K->S));
  mpz_fdiv_q(WZ2, WZ2, WZ1);
  if (!bneg) mpz_neg(WZ2, WZ2);
  pz_const(&s->im, WZ2, K);
}
static void recip_iter_w(CZ *y, const CZ *z, int n, const KIT *K) {
  for (int it = 0; it < n; it++) {
    cz_mul(&WQt1, z, y, K, 0);
    cz_cst(&WQt2, 2, 0, K);
    cz_sub(&WQt3, &WQt2, &WQt1, K);
    cz_mul(&WQt1, y, &WQt3, K, 0);
    cz_set(y, &WQt1, K->nm);
  }
}
static void recip_y_w(CZ *y, const CZ *z, const KIT *K) {
  int k = (K->S - 1) - zcbits_c0(z);
  if (k < 0) k = 0;
  if (k == 0) {
    recip_seed_w(y, z, K);
    recip_iter_w(y, z, nsteps_of(K), K);
    return;
  }
  mpz_set_ui(WZK, 1);
  mpz_mul_2exp(WZK, WZK, (unsigned long)k);
  mpz_set_ui(WZ0, 0);
  cz_kmul(&WQzp, z, WZK, WZ0, K);
  recip_seed_w(y, &WQzp, K);
  recip_iter_w(y, &WQzp, nsteps_of(K), K);
  cz_kmul(&WQt2, y, WZK, WZ0, K);
  cz_set(y, &WQt2, K->nm);
}
static int crecip_ok_w(CZ *out, const CZ *z, const KIT *K) {
  recip_y_w(&WQy, z, K);
  cz_mul(&WQt1, z, &WQy, K, 1);
  cz_cst(&WQt2, 1, 0, K);
  cz_sub(&WQd, &WQt2, &WQt1, K);
  zmagC(WZE, &WQd, K);  
  mpz_set_ui(WZ3, 1);
  mpz_mul_2exp(WZ3, WZ3, (unsigned long)K->S);
  int ok = mpz_cmp(WZE, WZ3) < 0;
  zmagC(WZ4, &WQy, K);
  mpz_mul(WZ4, WZ4, WZE);
  mpz_sub(WZ3, WZ3, WZE);
  if (mpz_sgn(WZ3) > 0) {
    mpz_add(WZ4, WZ4, WZ3);
    mpz_sub_ui(WZ4, WZ4, 1);
    mpz_fdiv_q(WZE, WZ4, WZ3);
  } else {
    mpz_set_ui(WZE, 0);
  }
  cz_set(out, &WQy, K->nm);
  cz_addErr(out, WZE, WZE);
  return ok;
}
static void sqrt_seed_w(CZ *s, const CZ *z, const KIT *K) {
  int aneg = mpz_sgn(z->re.c[0]) < 0, bneg = mpz_sgn(z->im.c[0]) < 0;
  mpz_abs(WZ1, z->re.c[0]);
  mpz_mul_2exp(WZ1, WZ1, (unsigned long)K->S);  
  mpz_abs(WZ2, z->im.c[0]);
  mpz_mul_2exp(WZ2, WZ2, (unsigned long)K->S);  
  mpz_mul(WZ3, WZ1, WZ1);
  mpz_addmul(WZ3, WZ2, WZ2);
  mpz_sqrt(WZ3, WZ3);  
  if (aneg) {
    mpz_sub(WZ4, WZ3, WZ1);
    if (mpz_sgn(WZ4) < 0) mpz_set_ui(WZ4, 0);
    mpz_add(WZ5, WZ3, WZ1);
  } else {
    mpz_add(WZ4, WZ3, WZ1);
    mpz_sub(WZ5, WZ3, WZ1);
    if (mpz_sgn(WZ5) < 0) mpz_set_ui(WZ5, 0);
  }
  mpz_fdiv_q_2exp(WZ4, WZ4, 1);
  mpz_sqrt(WZ4, WZ4);
  pz_const(&s->re, WZ4, K);
  mpz_fdiv_q_2exp(WZ5, WZ5, 1);
  mpz_sqrt(WZ5, WZ5);
  if (bneg) mpz_neg(WZ5, WZ5);
  pz_const(&s->im, WZ5, K);
}
static void rsqrt_iter_w(CZ *r, const CZ *zh, int n, const KIT *K) {
  for (int it = 0; it < n; it++) {
    cz_mul(&WSt, r, r, K, 0);
    cz_mul(&WSu, zh, &WSt, K, 0);
    cz_cstD(&WSc, 3, 0, 1, K);
    cz_sub(&WSt, &WSc, &WSu, K);
    cz_mul(&WSu, r, &WSt, K, 0);
    cz_set(r, &WSu, K->nm);
  }
}
static void sqrt_y0_w(CZ *y, const CZ *z, const KIT *K) {
  sqrt_seed_w(&WSs, z, K);
  recip_seed_w(&WSr, &WSs, K);
  cz_cstD(&WSc, 1, 0, 1, K);
  cz_mul(&WSzh, z, &WSc, K, 0);
  rsqrt_iter_w(&WSr, &WSzh, nsteps_of(K), K);
  cz_mul(y, z, &WSr, K, 0);
}
static void sqrt_y_w(CZ *y, const CZ *z, const KIT *K) {
  int k = (K->S - 2) - zcbits_c0(z);
  if (k < 0) k = 0;
  k >>= 1;
  if (k == 0) {
    sqrt_y0_w(y, z, K);
    return;
  }
  mpz_set_ui(WZK, 1);
  mpz_mul_2exp(WZK, WZK, (unsigned long)(2 * k));
  mpz_set_ui(WZ0, 0);
  cz_kmul(&WSzp, z, WZK, WZ0, K);
  sqrt_y0_w(&WSd, &WSzp, K);
  cz_cstD(&WSc, 1, 0, k, K);
  cz_mul(y, &WSd, &WSc, K, 0);
}
static int csqrt_ok_w(CZ *out, const CZ *z, const KIT *K) {
  int nm = K->nm;
  sqrt_y_w(&WSy, z, K);
  pz_mag1(WZ1, &WSy.re, nm);
  mpz_mul_2exp(WZ2, WSy.re.c[0], 1);
  int ok = mpz_cmp(WZ1, WZ2) < 0;
  mpz_sub(WZ3, WZ2, WZ1);
  if (mpz_sgn(WZ3) < 0) mpz_set_ui(WZ3, 0);
  cz_mul(&WSt, &WSy, &WSy, K, 1);
  cz_sub(&WSd, z, &WSt, K);
  zmagC(WZ4, &WSd, K);
  mpz_mul_2exp(WZ4, WZ4, (unsigned long)K->S);
  if (mpz_sgn(WZ3) > 0) {
    mpz_add(WZ4, WZ4, WZ3);
    mpz_sub_ui(WZ4, WZ4, 1);
    mpz_fdiv_q(WZE, WZ4, WZ3);
  } else {
    mpz_set_ui(WZE, 0);
  }
  cz_set(out, &WSy, nm);
  cz_addErr(out, WZE, WZE);
  return ok;
}
static void kins_run_w(const KIT *K, const CZ *env, int nenv, const KPROGT *P, CZ *regs, int *flag, int *ffi, char *fft, int *ffa) {
  int nm = K->nm;
  *flag = 1;
  *ffi = -1;
  *fft = '-';
  *ffa = 0;
  for (int r = 0; r < P->n && !UNS; r++) {
    const KI *I = &P->ins[r];
    CZ *z = &regs[r];
    int ok = 1;
#define WGET(i) (((i) >= 0 && (i) < r) ? &regs[(i)] : &WZERO)
    switch (I->op) {
      case 'v':
        if (I->a >= 0 && I->a < nenv)
          cz_set(z, &env[I->a], nm);
        else
          cz_zero(z, nm);
        break;
      case 'c': cz_cst_z(z, I->kz, I->kiz, K); break;
      case 'a': cz_add(z, WGET(I->a), WGET(I->b), K); break;
      case 's': cz_sub(z, WGET(I->a), WGET(I->b), K); break;
      case 'm': cz_mul(z, WGET(I->a), WGET(I->b), K, 1); break;
      case 'n': cz_neg(z, WGET(I->a), nm); break;
      case 'k': cz_kmul(z, WGET(I->a), I->kz, I->kiz, K); break;
      case 'p': {
        const CZ *A = WGET(I->a);
        int m = I->b >= 2 ? I->b - 2 : 0;
        cz_set(&WKP1, A, nm);
        for (int q = 0; q < m; q++) {
          cz_mul(&WKP2, &WKP1, A, K, 1);
          cz_set(&WKP1, &WKP2, nm);
        }
        cz_mul(z, &WKP1, A, K, 1);
        break;
      }
      case 'd':
        pz_cstD_z(&z->re, I->kz, I->e, K);
        pz_cstD_z(&z->im, I->kiz, I->e, K);
        break;
      case 'i': ok = crecip_ok_w(z, WGET(I->a), K); break;
      case 'r': ok = csqrt_ok_w(z, WGET(I->a), K); break;
      case 'j':
        cz_set(z, WGET(I->a), nm);
        pz_neg(&z->im, &z->im, nm);
        break;
      default: die("kins op");
    }
#undef WGET
    if (!ok) {
      if (*ffi < 0) {
        *ffi = r;
        *fft = I->op;
        *ffa = I->a;
      }
      *flag = 0;
    }
  }
}
static void hull_pz(mpz_t c, mpz_t r, const PZ *x, const KIT *K) {
  int nm = K->nm;
  mpz_set(c, x->c[0]);
  mpz_abs(WZ5, x->c[0]);
  mpz_add(WZT, x->bd, WZ5);
  if (zlt_pow2(WZT, K->W - 1)) {
    pz_l1(r, x, nm);
    mpz_sub(r, r, WZ5);
    mpz_add(r, r, x->e);
  } else {
    pz_mag1(r, x, nm);
    mpz_add(r, r, WZ5);
  }
}
static void put_hull_z(const CZ *z, const KIT *K) {
  hull_pz(HC0, HR0, &z->re, K);
  hull_pz(HC1, HR1, &z->im, K);
  gmp_printf("%Zd %Zd %Zd %Zd", HC0, HC1, HR0, HR1);
}
static int newton_x_w(void) {
  const KIT *K0 = &KS[0];
  for (int i = 1; i <= Kcd; i++) {
    const KIT *K = &KS[i], *Kp = &KS[i - 1];
    for (int a = 0; a < NU; a++) cz_cast(&WXT[a], Kp, K, &WXC[a]);
    parenv_w(WENV, K, Kk);
    for (int a = 0; a < NU; a++) cz_set(&WENV[Kk + a], &WXT[a], K->nm);
    tvalues_w(K, 1, WENV, Kk + NU, PR_ROWS, WREG);
    for (int a = 0; a < NU; a++) {
      int o = PR_ROWS->out[a];
      if (o >= 0 && o < PR_ROWS->n)
        cz_set(&WFV[a], &WREG[o], K->nm);
      else
        cz_zero(&WFV[a], K->nm);
    }
    for (int a = 0; a < NU; a++) {
      CZ *acc = &WT3;
      cz_zero(acc, K->nm);
      for (int j = 0; j < NU; j++) {
        cz_cast(&WT2, K0, K, &WY0C[a * NU + j]);
        cz_mul(&WT1, &WT2, &WFV[j], K, 0);
        cz_add(acc, acc, &WT1, K);
      }
      cz_sub(&WXC[a], &WXT[a], acc, K);
    }
    if (UNS) return 0;
  }
  return 1;
}
 
static int ct_from_cz(CT *z, const CZ *x, int nm) {
  const PZ *xs[2] = {&x->re, &x->im};
  PM *zs[2] = {&z->re, &z->im};
  for (int q = 0; q < 2; q++) {
    for (int k = 0; k < nm; k++)
      if (!mpz_to_i128(xs[q]->c[k], &zs[q]->c[k], BDLIM_BITS)) return 0;
    i128 b;
    if (!mpz_to_i128(xs[q]->bd, &b, BDLIM_BITS)) return 0;
    zs[q]->bd = (u128)b;
    mpz_set(zs[q]->e, xs[q]->e);
  }
  return 1;
}

 
static CT *CH_ENV, *CH_R1, *CH_R2, *CH_E2, *CH_E3;
static int CH_ENVc, CH_R1c, CH_R2c, CH_E2c, CH_E3c;
static CZ *CHW_ENV, *CHW_R1, *CHW_R2, *CHW_E2, *CHW_E3;
static int CHW_ENVc, CHW_R1c, CHW_R2c, CHW_E2c, CHW_E3c;
static CT CH_KM, CH_CST;
static mpz_t CH_RR[NU], CH_RI[NU], CH_PZ;
static int *CH_OUTS2, *CH_SRC3, *CH_H1, *CH_H2;
static int CH_OUTS2c, CH_SRC3c, CH_H1c, CH_H2c;
static long STAT_CHAIN_WIDE;
static int range_unsure(void) {
  return UNS && strstr(UNSWHY, ">= 2^") && !strstr(UNSWHY, "wide");  
}
static void do_chain(char *p) {
  EMODE = 0;
  UNS = 0;
  UNSWHY[0] = 0;
  PFC = 0;
  PHASE = "chain";
  int mode = (int)tok_long(&p), hid = (int)tok_long(&p), W = (int)tok_long(&p);
  char *rn = tok_next(&p);
  PR_ROWS = rn ? prog_find(rn) : NULL;
  Kcd = (int)tok_long(&p);
  Kyd = (int)tok_long(&p);
  int gR = (int)tok_long(&p), gM = (int)tok_long(&p);
  Kk = 3;
  KW = W;
  int bad = 0;
  if (W < 160 || Kcd < 0 || Kcd > DMX || gR < 0 || gR > DMX || gM < 0 || gM > DMX) die("CHAIN kit args");
  for (int g = 0; g <= DMX; g++) kit_set(&KS[g], g, W);
  winputs_init();
  for (int t = 0; t < 3; t++) {
    tok_mpz(&p, WPC[t]);
    if (!mpz_to_i128(WPC[t], &PC[t], 126)) bad = 1;
  }
  for (int t = 0; t < 3; t++) {
    tok_mpz(&p, WHH[t]);
    if (!mpz_to_i128(WHH[t], &HH[t], 126)) bad = 1;
  }
  const KIT *K0 = &KS[0];
  for (int a = 0; a < NU; a++) {
    tok_mpz(&p, WX0[a][0]);
    pconst_z(&XC[a].re, WX0[a][0], K0);
    tok_mpz(&p, WX0[a][1]);
    pconst_z(&XC[a].im, WX0[a][1], K0);
  }
  for (int q = 0; q < NU * NU; q++) {
    tok_mpz(&p, WY0[q][0]);
    pconst_z(&Y0C[q].re, WY0[q][0], K0);
    tok_mpz(&p, WY0[q][1]);
    pconst_z(&Y0C[q].im, WY0[q][1], K0);
  }
  for (int j = 0; j < NU; j++) tok_mpz(&p, CH_RR[j]);
  for (int j = 0; j < NU; j++) tok_mpz(&p, CH_RI[j]);
  long kk = tok_long(&p);
  int r86 = (int)tok_long(&p);
  char *p3n = tok_next(&p);
  int nfr = (int)tok_long(&p), nk2 = (int)tok_long(&p), nout2 = (int)tok_long(&p), n3 = (int)tok_long(&p);
  int nh1 = (int)tok_long(&p), nh2 = (int)tok_long(&p);
  if (nfr < 0 || nk2 < 0 || nout2 < 0 || n3 < 0 || nh1 < 0 || nh2 < 0) die("CHAIN counts");
  KBAD = 0;
  kins_read(&KP_FR, nfr);
  kins_read(&KP_K2, nk2);
  int kbad_inline = KBAD;
  CH_OUTS2 = grow_ints(CH_OUTS2, &CH_OUTS2c, nout2);
  CH_SRC3 = grow_ints(CH_SRC3, &CH_SRC3c, n3);
  CH_H1 = grow_ints(CH_H1, &CH_H1c, nh1);
  CH_H2 = grow_ints(CH_H2, &CH_H2c, nh2);
  read_int_line(CH_OUTS2, nout2);
  read_int_line(CH_SRC3, n3);
  read_int_line(CH_H1, nh1);
  read_int_line(CH_H2, nh2);
  KPROGT *P3 = (p3n && strcmp(p3n, "-")) ? kprog_find(p3n) : NULL;
  if (!PR_ROWS) {
    chain_reply_bad("ERR", "rows program not loaded");
    return;
  }
  if (mode == 0 && !P3) {
    chain_reply_bad("ERR", "prog3 not loaded");
    return;
  }
  if (mode == 0 && (80 + kk < 0)) {
    chain_reply_bad("ERR", "negative shift 80 + kk");  
    return;
  }
  if (bad) unsure("CHAIN inputs >= 2^126");
  const KIT *KR = &KS[gR], *KM = &KS[gM], *KC = &KS[Kcd];
  int f1 = 1, f2 = 1, f3 = 1, i1 = -1, i2 = -1, i3 = -1, a1 = 0, a2 = 0, a3 = 0;
  char t1 = '-', t2 = '-', t3 = '-';
  BANKT *B = NULL;
  int wide = 0;
   
  if (!UNS && kbad_inline) unsure("CHAIN k scale >= 2^100 (wide)");  
  if (!UNS) {
    PHASE = "chain newton";
    newton_x();
  }
  CH_ENV = grow_cts(CH_ENV, &CH_ENVc, 3 + NU);
  if (!UNS) {
    PHASE = "chain env";
    parenv(CH_ENV, KM, 3, PC, HH);
    for (int j = 0; j < NU; j++) {
      ccast(&TP1, KC, KR, &XC[j]);
      csan(&TP1, &TP1, KR);
      ccast(&CH_ENV[3 + j], KR, KM, &TP1);
      caddErr(&CH_ENV[3 + j], CH_RR[j], CH_RI[j]);
    }
  }
  CH_R1 = grow_cts(CH_R1, &CH_R1c, nfr + 1);
  if (!UNS) {
    PHASE = "chain front";
    kins_run(KM, CH_ENV, 3 + NU, &KP_FR, CH_R1, &f1, &i1, &t1, &a1);
  }
  if (mode == 0) {
    CH_E2 = grow_cts(CH_E2, &CH_E2c, nout2 + 1);
    CH_R2 = grow_cts(CH_R2, &CH_R2c, nk2 + 1);
    CH_E3 = grow_cts(CH_E3, &CH_E3c, n3 + 1);
    if (!UNS) {
      PHASE = "chain stage2";
      for (int q = 0; q < nout2; q++) {
        int r = CH_OUTS2[q];
        ct_set(&CH_E2[q], (r >= 0 && r < nfr) ? &CH_R1[r] : &ZERO_CT, KM->nm);
      }
      kins_run(KM, CH_E2, nout2, &KP_K2, CH_R2, &f2, &i2, &t2, &a2);
    }
    if (!UNS) {
      PHASE = "chain stage3";
      mpz_set_ui(XZ3, 1);
      mpz_mul_2exp(XZ3, XZ3, (unsigned long)(80 + kk));
      mpz_set_ui(XZ4, 0);
      pcstD_z(&CH_CST.re, XZ3, 80, KM);
      pcstD_z(&CH_CST.im, XZ4, 80, KM);
      cmul(&CH_KM, (r86 >= 0 && r86 < nk2) ? &CH_R2[r86] : &ZERO_CT, &CH_CST, KM, 1);
      for (int q = 0; q < n3; q++) {
        int s = CH_SRC3[q];
        if (s == -1)
          ct_set(&CH_E3[q], &CH_KM, KM->nm);
        else
          ct_set(&CH_E3[q], (s >= 0 && s < nk2) ? &CH_R2[s] : &ZERO_CT, KM->nm);
      }
    }
    if (!UNS) {
      B = bank_take(hid, P3->n + 1, 0);
      B->K = *KM;
      B->n = P3->n;
      kins_run(KM, CH_E3, n3, P3, B->regs, &f3, &i3, &t3, &a3);
    }
  }
   
  if (range_unsure() || (UNS && kbad_inline)) {
    if (B) B->used = 0;
    B = NULL;
    UNS = 0;
    UNSWHY[0] = 0;
    wide = 1;
    STAT_CHAIN_WIDE++;
    wext_init();
    f1 = f2 = f3 = 1;
    i1 = i2 = i3 = -1;
    a1 = a2 = a3 = 0;
    t1 = t2 = t3 = '-';
    for (int a = 0; a < NU; a++) {
      pz_const(&WXC[a].re, WX0[a][0], K0);
      pz_const(&WXC[a].im, WX0[a][1], K0);
    }
    for (int q = 0; q < NU * NU; q++) {
      pz_const(&WY0C[q].re, WY0[q][0], K0);
      pz_const(&WY0C[q].im, WY0[q][1], K0);
    }
    PHASE = "wchain newton";
    newton_x_w();
    CHW_ENV = grow_czs(CHW_ENV, &CHW_ENVc, 3 + NU);
    if (!UNS) {
      PHASE = "wchain env";
      parenv_w(CHW_ENV, KM, 3);
      for (int j = 0; j < NU; j++) {
        cz_cast(&WT1, KC, KR, &WXC[j]);
        cz_san(&WT1, &WT1, KR);
        cz_cast(&CHW_ENV[3 + j], KR, KM, &WT1);
        cz_addErr(&CHW_ENV[3 + j], CH_RR[j], CH_RI[j]);
      }
    }
    CHW_R1 = grow_czs(CHW_R1, &CHW_R1c, nfr + 1);
    if (!UNS) {
      PHASE = "wchain front";
      kins_run_w(KM, CHW_ENV, 3 + NU, &KP_FR, CHW_R1, &f1, &i1, &t1, &a1);
    }
    if (mode == 0) {
      CHW_E2 = grow_czs(CHW_E2, &CHW_E2c, nout2 + 1);
      CHW_R2 = grow_czs(CHW_R2, &CHW_R2c, nk2 + 1);
      CHW_E3 = grow_czs(CHW_E3, &CHW_E3c, n3 + 1);
      if (!UNS) {
        PHASE = "wchain stage2";
        for (int q = 0; q < nout2; q++) {
          int r = CH_OUTS2[q];
          cz_set(&CHW_E2[q], (r >= 0 && r < nfr) ? &CHW_R1[r] : &WZERO, KM->nm);
        }
        kins_run_w(KM, CHW_E2, nout2, &KP_K2, CHW_R2, &f2, &i2, &t2, &a2);
      }
      if (!UNS) {
        PHASE = "wchain stage3";
        mpz_set_ui(WZ3, 1);
        mpz_mul_2exp(WZ3, WZ3, (unsigned long)(80 + kk));
        mpz_set_ui(WZ4, 0);
        pz_cstD_z(&CHW_CST.re, WZ3, 80, KM);
        pz_cstD_z(&CHW_CST.im, WZ4, 80, KM);
        cz_mul(&CHW_KM, (r86 >= 0 && r86 < nk2) ? &CHW_R2[r86] : &WZERO, &CHW_CST, KM, 1);
        for (int q = 0; q < n3; q++) {
          int s = CH_SRC3[q];
          if (s == -1)
            cz_set(&CHW_E3[q], &CHW_KM, KM->nm);
          else
            cz_set(&CHW_E3[q], (s >= 0 && s < nk2) ? &CHW_R2[s] : &WZERO, KM->nm);
        }
      }
      if (!UNS) {
        B = bank_take(hid, P3->n + 1, 1);
        B->K = *KM;
        B->n = P3->n;
        kins_run_w(KM, CHW_E3, n3, P3, B->zregs, &f3, &i3, &t3, &a3);
      }
    }
  }
  if (UNS) {
    if (B) B->used = 0;
    printf("ST UNSURE %s\nEND\n", UNSWHY);
    fflush(stdout);
    return;
  }
  printf("ST OK\nCW %d\nFL %d %d %c %d %d %d %c %d %d %d %c %d\n", wide, f1, i1, t1, a1, f2, i2, t2, a2, f3, i3, t3, a3);
  for (int q = 0; q < nh1; q++) {
    int r = CH_H1[q];
    printf("H1 %d ", r);
    if (wide)
      put_hull_z((r >= 0 && r < nfr) ? &CHW_R1[r] : &WZERO, KM);
    else
      put_hull((r >= 0 && r < nfr) ? &CH_R1[r] : &ZERO_CT, KM);
    putchar('\n');
  }
  for (int q = 0; q < nh2; q++) {
    int r = CH_H2[q];
    int in = (mode == 0 && r >= 0 && r < nk2);
    printf("H2 %d ", r);
    if (wide) {
      const CZ *z = in ? &CHW_R2[r] : &WZERO;
      put_hull_z(z, KM);
      putchar(' ');
      put_mpz(stdout, z->re.e);
    } else {
      const CT *z = in ? &CH_R2[r] : &ZERO_CT;
      put_hull(z, KM);
      putchar(' ');
      put_mpz(stdout, z->re.e);
    }
    putchar('\n');
  }
  printf("END\n");
  fflush(stdout);
}

 
static CT TN0, TN1;
static int *TN_REG;
static int TN_REGc;
static void do_tnode(char *p) {
  EMODE = 0;
  UNS = 0;
  UNSWHY[0] = 0;
  PHASE = "tnode";
  int hid = (int)tok_long(&p);
  int kx[3], ix[3];
  for (int a = 0; a < 3; a++) {
    kx[a] = (int)tok_long(&p);
    ix[a] = (int)tok_long(&p);
  }
  int nreg = (int)tok_long(&p), dbpos = (int)tok_long(&p);
  if (nreg < 0 || nreg > 100000) die("TNODE nreg");
  TN_REG = grow_ints(TN_REG, &TN_REGc, nreg);
  for (int s = 0; s < nreg; s++) TN_REG[s] = (int)tok_long(&p);
  BANKT *B = bank_find(hid);
  if (!B) {
    chain_reply_bad("ERR", "bank not loaded");
    return;
  }
  for (int a = 0; a < 3; a++)
    if (kx[a] < 0 || kx[a] > 100) {
      chain_reply_bad("ERR", "TNODE depth");
      return;
    }
  const KIT *K = &B->K;
  int nm = K->nm;
  static char *obuf = NULL;
  static size_t ocap = 0;
  size_t olen = 0;
  if (!obuf) {
    ocap = 1 << 20;
    obuf = (char *)malloc(ocap);
  }
  char tmp[4096];
  for (int s = 0; s < nreg && !UNS; s++) {
    int r = TN_REG[s];
    if (B->wide) {
      if (r >= 0 && r < B->n) {
        if (!ct_from_cz(&TN0, &B->zregs[r], nm)) {
          unsure("tnode wide bank register >= 2^117");
          break;
        }
      } else {
        ct_set(&TN0, &ZERO_CT, nm);
      }
    } else {
      ct_set(&TN0, (r >= 0 && r < B->n) ? &B->regs[r] : &ZERO_CT, nm);
    }
    for (int a = 0; a < 3 && !UNS; a++) {
      i128 cn = (i128)(2 * ix[a] + 1) - (((i128)1) << kx[a]);
      presAff(&TN1.re, K, a, cn, 1, kx[a], &TN0.re);
      presAff(&TN1.im, K, a, cn, 1, kx[a], &TN0.im);
      ct_set(&TN0, &TN1, nm);
    }
    if (UNS) break;
    hull_pm(HC0, HR0, &TN0.re, K);
    hull_pm(HC1, HR1, &TN0.im, K);
    int n = snprintf(tmp, sizeof tmp, "TH ");
    n += gmp_snprintf(tmp + n, sizeof tmp - (size_t)n, "%Zd %Zd %Zd %Zd\n", HC0, HC1, HR0, HR1);
    if (s == dbpos) {
      char b[6][64];
      i128 v[6] = {TN0.re.c[AXK[0]], TN0.re.c[AXK[1]], TN0.re.c[AXK[2]], TN0.im.c[AXK[0]], TN0.im.c[AXK[1]], TN0.im.c[AXK[2]]};
      char c0r[64], c0i[64];
      i128_str(c0r, TN0.re.c[0]);
      i128_str(c0i, TN0.im.c[0]);
      for (int q = 0; q < 6; q++) i128_str(b[q], v[q]);
      n += snprintf(tmp + n, sizeof tmp - (size_t)n, "TD %s %s %s %s %s %s %s %s\n", c0r, c0i, b[0], b[1], b[2], b[3], b[4], b[5]);
    }
    if (olen + (size_t)n + 1 > ocap) {
      ocap = 2 * (olen + (size_t)n + 1);
      obuf = (char *)realloc(obuf, ocap);
    }
    memcpy(obuf + olen, tmp, (size_t)n);
    olen += (size_t)n;
  }
  if (UNS) {
    printf("ST UNSURE %s\nEND\n", UNSWHY);
    fflush(stdout);
    return;
  }
  fputs("ST OK\n", stdout);
  fwrite(obuf, 1, olen, stdout);
  fputs("END\n", stdout);
  fflush(stdout);
}

 
static void out_pm_raw(int reg, const char *part, const PM *x, int nm) {
  char b[64];
  printf("TX %d %s ", reg, part);
  put_mpz(stdout, x->e);
  putchar(' ');
  mpz_set_u128(XZ5, x->bd);
  put_mpz(stdout, XZ5);
  for (int k = 0; k < nm; k++) {
    putchar(' ');
    fputs(i128_str(b, x->c[k]), stdout);
  }
  putchar('\n');
}
static void out_pz_raw(int reg, const char *part, const PZ *x, int nm) {
  printf("TX %d %s ", reg, part);
  put_mpz(stdout, x->e);
  putchar(' ');
  put_mpz(stdout, x->bd);
  for (int k = 0; k < nm; k++) {
    putchar(' ');
    put_mpz(stdout, x->c[k]);
  }
  putchar('\n');
}
static void do_texport(char *p) {
  int hid = (int)tok_long(&p), nreg = (int)tok_long(&p);
  BANKT *B = bank_find(hid);
  if (!B || nreg < 0) {
    chain_reply_bad("ERR", "bank not loaded");
    return;
  }
  printf("ST OK\n");
  for (int s = 0; s < nreg; s++) {
    int r = (int)tok_long(&p);
    if (B->wide) {
      if (r >= 0 && r < B->n) {
        out_pz_raw(r, "re", &B->zregs[r].re, B->K.nm);
        out_pz_raw(r, "im", &B->zregs[r].im, B->K.nm);
      } else {
        out_pm_raw(r, "re", &ZERO_CT.re, B->K.nm);
        out_pm_raw(r, "im", &ZERO_CT.im, B->K.nm);
      }
    } else {
      const CT *z = (r >= 0 && r < B->n) ? &B->regs[r] : &ZERO_CT;
      out_pm_raw(r, "re", &z->re, B->K.nm);
      out_pm_raw(r, "im", &z->im, B->K.nm);
    }
  }
  printf("END\n");
  fflush(stdout);
}

 
static CT *FA_ENV;
static int FA_ENVc;
static CT FA_KN, FA_KD, FA_KT;
static mpz_t FA_HC[17][2], FA_HR[17][2];
static int nzT_pm(const PM *x, int nm) {  
  mag1(XZ1, x, nm);
  mpz_set_i128(XZ2, x->c[0]);
  mpz_mul_2exp(XZ2, XZ2, 1);
  if (mpz_cmp(XZ1, XZ2) < 0) return 1;
  mpz_neg(XZ2, XZ2);
  return mpz_cmp(XZ1, XZ2) < 0;
}
static void do_fact(char *p) {
  EMODE = 0;
  UNS = 0;
  UNSWHY[0] = 0;
  PFC = 0;
  PHASE = "fact";
  int W = (int)tok_long(&p);
  char *rn = tok_next(&p), *kn = tok_next(&p), *pn = tok_next(&p);
  PR_ROWS = rn ? prog_find(rn) : NULL;
  PROG *PK = kn ? prog_find(kn) : NULL, *PP = pn ? prog_find(pn) : NULL;
  int gR = (int)tok_long(&p), gM = (int)tok_long(&p);
  Kcd = (int)tok_long(&p);
  Kyd = (int)tok_long(&p);
  Kk = 3;
  KW = W;
  int bad = 0;
  if (W < 160 || Kcd < 0 || Kcd > DMX || gR < 0 || gR > DMX || gM < 0 || gM > DMX) die("FACT kit args");
  for (int g = 0; g <= DMX; g++) kit_set(&KS[g], g, W);
  winputs_init();
  for (int t = 0; t < 3; t++) {
    tok_mpz(&p, WPC[t]);
    if (!mpz_to_i128(WPC[t], &PC[t], 126)) bad = 1;
  }
  for (int t = 0; t < 3; t++) {
    tok_mpz(&p, WHH[t]);
    if (!mpz_to_i128(WHH[t], &HH[t], 126)) bad = 1;
  }
  const KIT *K0 = &KS[0];
  for (int a = 0; a < NU; a++) {
    tok_mpz(&p, WX0[a][0]);
    pconst_z(&XC[a].re, WX0[a][0], K0);
    tok_mpz(&p, WX0[a][1]);
    pconst_z(&XC[a].im, WX0[a][1], K0);
  }
  for (int q = 0; q < NU * NU; q++) {
    tok_mpz(&p, WY0[q][0]);
    pconst_z(&Y0C[q].re, WY0[q][0], K0);
    tok_mpz(&p, WY0[q][1]);
    pconst_z(&Y0C[q].im, WY0[q][1], K0);
  }
  for (int j = 0; j < NU; j++) tok_mpz(&p, CH_RR[j]);
  for (int j = 0; j < NU; j++) tok_mpz(&p, CH_RI[j]);
  int npo = (int)tok_long(&p);
  int po[16];
  if (npo < 0 || npo > 16) die("FACT npo");
  for (int c = 0; c < npo; c++) po[c] = (int)tok_long(&p);
  if (!PR_ROWS || !PK || !PP) {
    chain_reply_bad("ERR", "program not loaded");
    return;
  }
  if (bad) unsure("FACT inputs >= 2^126");
  const KIT *KR = &KS[gR], *KM = &KS[gM], *KC = &KS[Kcd];
  int nm = KM->nm;
  if (!UNS) {
    PHASE = "fact newton";
    newton_x();
  }
  FA_ENV = grow_cts(FA_ENV, &FA_ENVc, 3 + NU);
  if (!UNS) {
    PHASE = "fact env";
    parenv(FA_ENV, KM, 3, PC, HH);
    for (int j = 0; j < NU; j++) {
      ccast(&TP1, KC, KR, &XC[j]);
      csan(&TP1, &TP1, KR);
      ccast(&FA_ENV[3 + j], KR, KM, &TP1);
      caddErr(&FA_ENV[3 + j], CH_RR[j], CH_RI[j]);
    }
  }
  int hb = 1;
  if (!UNS) {
    PHASE = "fact plain";
    tvalues(KM, 0, FA_ENV, 3 + NU, PP, REG);
    for (int c = 0; c < npo && !UNS; c++) {
      int reg = po[c];
      const CT *z = (reg >= 0 && reg < PP->n) ? &REG[reg] : &ZERO_CT;
      hull_pm(FA_HC[c][0], FA_HR[c][0], &z->re, KM);
      hull_pm(FA_HC[c][1], FA_HR[c][1], &z->im, KM);
      hull_pm(HC0, HR0, &z->re, KM);  
      hull_pm(HC1, HR1, &z->im, KM);
      if (!(mpz_cmp(HR0, FA_HR[c][0]) <= 0 && mpz_cmp(HR1, FA_HR[c][1]) <= 0)) hb = 0;
    }
    hull_pm(FA_HC[npo][0], FA_HR[npo][0], &FA_ENV[3].re, KM);
    hull_pm(FA_HC[npo][1], FA_HR[npo][1], &FA_ENV[3].im, KM);
    hull_pm(HC0, HR0, &FA_ENV[3].re, KM);
    hull_pm(HC1, HR1, &FA_ENV[3].im, KM);
    if (!(mpz_cmp(HR0, FA_HR[npo][0]) <= 0 && mpz_cmp(HR1, FA_HR[npo][1]) <= 0)) hb = 0;
  }
  if (!UNS) {
    PHASE = "fact kill";
    tvalues(KM, 0, FA_ENV, 3 + NU, PK, REG);
    int o0 = PK->nout > 0 ? PK->out[0] : 0, o1 = PK->nout > 1 ? PK->out[1] : 0;
    ct_set(&FA_KN, (o0 >= 0 && o0 < PK->n) ? &REG[o0] : &ZERO_CT, nm);
    ct_set(&FA_KD, (o1 >= 0 && o1 < PK->n) ? &REG[o1] : &ZERO_CT, nm);
    pneg(&FA_KD.im, &FA_KD.im, nm);  
    cmul(&FA_KT, &FA_KN, &FA_KD, KM, 1);
  }
  if (UNS) {
    printf("ST UNSURE %s\nEND\n", UNSWHY);
    fflush(stdout);
    return;
  }
  int nz4 = nzT_pm(&FA_ENV[4].im, nm) || nzT_pm(&FA_ENV[4].re, nm);
  int nz5 = nzT_pm(&FA_ENV[5].im, nm) || nzT_pm(&FA_ENV[5].re, nm);
  printf("ST OK\n");
  for (int c = 0; c < npo; c++) gmp_printf("HD %d %Zd %Zd %Zd %Zd\n", po[c], FA_HC[c][0], FA_HC[c][1], FA_HR[c][0], FA_HR[c][1]);
  gmp_printf("A2 %Zd %Zd %Zd %Zd\n", FA_HC[npo][0], FA_HC[npo][1], FA_HR[npo][0], FA_HR[npo][1]);
  printf("NZ %d %d\n", nz4, nz5);
  for (int part = 0; part < 2; part++) {
    const PM *x = part ? &FA_KT.im : &FA_KT.re;
    char b[64];
    printf("KT %s ", part ? "im" : "re");
    put_mpz(stdout, x->e);
    putchar(' ');
    mpz_set_u128(XZ5, x->bd);
    put_mpz(stdout, XZ5);
    for (int k = 0; k < nm; k++) {
      putchar(' ');
      fputs(i128_str(b, x->c[k]), stdout);
    }
    putchar('\n');
  }
  printf("HB %d\nEND\n", hb);
  fflush(stdout);
}

 
static CT *FH_REG;
static int FH_REGc;
 
static int FA_SCMODE;
static long FA_KA, FA_KB;
static CT FA_SC, FA_T1;
static int FA_SCINIT;
static void kill_scl(CT *x, long k, const KIT *K) {
  if (!FA_SCINIT) {
    ct_init(&FA_SC);
    ct_init(&FA_T1);
    FA_SCINIT = 1;
  }
  if (k >= 0) {
    if (k > 100) {
      unsure("kill scale 2^k with k > 100");
      return;
    }
    ckmul(&FA_T1, x, ((i128)1) << k, 0, K);
  } else {
    if (-k > 4096) {
      unsure("kill scale 2^k with k < -4096");
      return;
    }
    ccstD(&FA_SC, 1, 0, -k, K);
    cmul(&FA_T1, x, &FA_SC, K, 1);
  }
  ct_set(x, &FA_T1, K->nm);
}

static void do_facth(char *p) {
  EMODE = 0;
  UNS = 0;
  UNSWHY[0] = 0;
  PFC = 0;
  PHASE = "facth";
  int W = (int)tok_long(&p);
  char *rn = tok_next(&p), *kn = tok_next(&p), *pn = tok_next(&p);
  PR_ROWS = rn ? prog_find(rn) : NULL;
  PROG *PK = kn ? prog_find(kn) : NULL;
  KPROGT *PP = pn ? kprog_find(pn) : NULL;
  int gR = (int)tok_long(&p), gM = (int)tok_long(&p);
  Kcd = (int)tok_long(&p);
  Kyd = (int)tok_long(&p);
  Kk = 3;
  KW = W;
  int bad = 0;
  if (W < 160 || Kcd < 0 || Kcd > DMX || gR < 0 || gR > DMX || gM < 0 || gM > DMX) die("FACTH kit args");
  for (int g = 0; g <= DMX; g++) kit_set(&KS[g], g, W);
  winputs_init();
  for (int t = 0; t < 3; t++) {
    tok_mpz(&p, WPC[t]);
    if (!mpz_to_i128(WPC[t], &PC[t], 126)) bad = 1;
  }
  for (int t = 0; t < 3; t++) {
    tok_mpz(&p, WHH[t]);
    if (!mpz_to_i128(WHH[t], &HH[t], 126)) bad = 1;
  }
  const KIT *K0 = &KS[0];
  for (int a = 0; a < NU; a++) {
    tok_mpz(&p, WX0[a][0]);
    pconst_z(&XC[a].re, WX0[a][0], K0);
    tok_mpz(&p, WX0[a][1]);
    pconst_z(&XC[a].im, WX0[a][1], K0);
  }
  for (int q = 0; q < NU * NU; q++) {
    tok_mpz(&p, WY0[q][0]);
    pconst_z(&Y0C[q].re, WY0[q][0], K0);
    tok_mpz(&p, WY0[q][1]);
    pconst_z(&Y0C[q].im, WY0[q][1], K0);
  }
  for (int j = 0; j < NU; j++) tok_mpz(&p, CH_RR[j]);
  for (int j = 0; j < NU; j++) tok_mpz(&p, CH_RI[j]);
  int nout = (int)tok_long(&p);
  int outs[16];
  if (nout < 0 || nout > 15) die("FACTH nout");
  for (int c = 0; c < nout; c++) outs[c] = (int)tok_long(&p);
  if (FA_SCMODE) {  
    FA_KA = tok_long(&p);
    FA_KB = tok_long(&p);
  } else {
    FA_KA = 0;
    FA_KB = 0;
  }
  if (!PR_ROWS || !PK || !PP) {
    chain_reply_bad("ERR", "program not loaded");
    return;
  }
  if (bad) unsure("FACTH inputs >= 2^126");
  const KIT *KR = &KS[gR], *KM = &KS[gM], *KC = &KS[Kcd];
  int nm = KM->nm;
  if (!UNS) {
    PHASE = "facth newton";
    newton_x();
  }
  FA_ENV = grow_cts(FA_ENV, &FA_ENVc, 3 + NU);
  if (!UNS) {
    PHASE = "facth env";
    parenv(FA_ENV, KM, 3, PC, HH);
    for (int j = 0; j < NU; j++) {
      ccast(&TP1, KC, KR, &XC[j]);
      csan(&TP1, &TP1, KR);
      ccast(&FA_ENV[3 + j], KR, KM, &TP1);
      caddErr(&FA_ENV[3 + j], CH_RR[j], CH_RI[j]);
    }
  }
  int kflag = 1, ffi = -1, ffa = 0, hb = 1, a2b = 1;
  char fft = '-';
  FH_REG = grow_cts(FH_REG, &FH_REGc, PP->n + 1);
  if (!UNS) {
    PHASE = "facth plain";
    kins_run(KM, FA_ENV, 3 + NU, PP, FH_REG, &kflag, &ffi, &fft, &ffa);
  }
  if (!UNS) {
    for (int c = 0; c < nout; c++) {
      int reg = outs[c];
      const CT *z = (reg >= 0 && reg < PP->n) ? &FH_REG[reg] : &ZERO_CT;
      hull_pm(FA_HC[c][0], FA_HR[c][0], &z->re, KM);
      hull_pm(FA_HC[c][1], FA_HR[c][1], &z->im, KM);
      hull_pm(HC0, HR0, &z->re, KM);  
      hull_pm(HC1, HR1, &z->im, KM);
      if (!(mpz_cmp(HR0, FA_HR[c][0]) <= 0 && mpz_cmp(HR1, FA_HR[c][1]) <= 0)) hb = 0;
    }
    hull_pm(FA_HC[nout][0], FA_HR[nout][0], &FA_ENV[3].re, KM);
    hull_pm(FA_HC[nout][1], FA_HR[nout][1], &FA_ENV[3].im, KM);
    hull_pm(HC0, HR0, &FA_ENV[3].re, KM);
    hull_pm(HC1, HR1, &FA_ENV[3].im, KM);
    if (!(mpz_cmp(HR0, FA_HR[nout][0]) <= 0 && mpz_cmp(HR1, FA_HR[nout][1]) <= 0)) a2b = 0;
  }
  if (!UNS) {
    PHASE = "facth kill";
    tvalues(KM, 0, FA_ENV, 3 + NU, PK, REG);
    int o0 = PK->nout > 0 ? PK->out[0] : 0, o1 = PK->nout > 1 ? PK->out[1] : 0;
    ct_set(&FA_KN, (o0 >= 0 && o0 < PK->n) ? &REG[o0] : &ZERO_CT, nm);
    ct_set(&FA_KD, (o1 >= 0 && o1 < PK->n) ? &REG[o1] : &ZERO_CT, nm);
    if (FA_KA || FA_KB) {  
      kill_scl(&FA_KN, FA_KA, KM);
      kill_scl(&FA_KD, FA_KB, KM);
    }
    pneg(&FA_KD.im, &FA_KD.im, nm);  
    cmul(&FA_KT, &FA_KN, &FA_KD, KM, 1);
  }
  if (UNS) {
    printf("ST UNSURE %s\nEND\n", UNSWHY);
    fflush(stdout);
    return;
  }
  int nz4 = nzT_pm(&FA_ENV[4].im, nm) || nzT_pm(&FA_ENV[4].re, nm);
  int nz5 = nzT_pm(&FA_ENV[5].im, nm) || nzT_pm(&FA_ENV[5].re, nm);
  printf("ST OK\n");
  for (int c = 0; c < nout; c++) gmp_printf("HD %d %Zd %Zd %Zd %Zd\n", outs[c], FA_HC[c][0], FA_HC[c][1], FA_HR[c][0], FA_HR[c][1]);
  gmp_printf("A2 %Zd %Zd %Zd %Zd\n", FA_HC[nout][0], FA_HC[nout][1], FA_HR[nout][0], FA_HR[nout][1]);
  printf("NZ %d %d\nKF %d\nHB %d %d\n", nz4, nz5, kflag, hb, a2b);
  for (int part = 0; part < 2; part++) {
    const PM *x = part ? &FA_KT.im : &FA_KT.re;
    char b[64];
    printf("KT %s ", part ? "im" : "re");
    put_mpz(stdout, x->e);
    putchar(' ');
    mpz_set_u128(XZ5, x->bd);
    put_mpz(stdout, XZ5);
    for (int k = 0; k < nm; k++) {
      putchar(' ');
      fputs(i128_str(b, x->c[k]), stdout);
    }
    putchar('\n');
  }
  printf("END\n");
  fflush(stdout);
}

 
static CT *CBW_Q;
static mpz_t CBW_LR[NU], CBW_LI[NU], CBW_RR[NU], CBW_RI[NU], CBW_D;
static int CBW_INIT;
static void do_contbw(char *p) {
  if (!CBW_INIT) {
    CBW_Q = ct_alloc(NU);
    for (int j = 0; j < NU; j++) {
      mpz_init(CBW_LR[j]);
      mpz_init(CBW_LI[j]);
      mpz_init(CBW_RR[j]);
      mpz_init(CBW_RI[j]);
    }
    mpz_init(CBW_D);
    CBW_INIT = 1;
  }
  EMODE = 0;
  UNS = 0;
  UNSWHY[0] = 0;
  PFC = 0;
  PHASE = "contbw";
  int pid = (int)tok_long(&p), np = (int)tok_long(&p);
  int pa[128], ph[128];
  if (np < 0 || np > 128) die("CONTBW path length");
  for (int i = 0; i < np; i++) {
    pa[i] = (int)tok_long(&p);
    ph[i] = (int)tok_long(&p);
    if (pa[i] < 0 || pa[i] > 2) die("CONTBW axis");
  }
  PARENTC *Q = NULL;
  for (int i = 0; i < NPARMAX; i++)
    if (PARS[i].used && PARS[i].pid == pid) Q = &PARS[i];
  if (!Q) {
    chain_reply_bad("UNSURE", "contbw: parent not loaded");
    return;
  }
  KIT KC, KR;
  kit_set(&KC, Q->cd, Q->W);
  kit_set(&KR, Q->gR, Q->W);
  for (int j = 0; j < NU; j++)
    for (int part = 0; part < 2; part++) {
      PM *x = part ? &TP1.im : &TP1.re;
      int n = (int)tok_long(&p);
      mpz_set_ui(CBW_D, 0);
      for (int k = 0; k < NMX; k++) x->c[k] = 0;
      for (int k = 0; k < n; k++) {
        tok_mpz(&p, TA);
        if (k < KC.nm) {
          i128 v;
          if (!mpz_to_i128(TA, &v, BDLIM_BITS)) {
            unsure("child centre digit >= 2^117");
            v = 0;
          }
          x->c[k] = v;
        } else {
          mpz_abs(TB, TA);
          mpz_add(CBW_D, CBW_D, TB);
        }
      }
      mpz_set(x->e, CBW_D);  
      x->bd = l1(x, KC.nm);
      if (part == 1) {
        ccast(&TP2, &KC, &KR, &TP1);
        csan(&CBW_Q[j], &TP2, &KR);
      }
    }
  for (int j = 0; j < NU; j++) tok_mpz(&p, CBW_RR[j]);
  for (int j = 0; j < NU; j++) tok_mpz(&p, CBW_RI[j]);
  if (Q->big) unsure("parent >= 2^117 (i128 copy not exact)");
  int ok = 1;
  if (!UNS) {
    for (int j = 0; j < NU; j++) {
      ct_set(&TP1, &Q->PRx[j], KR.nm);
      for (int i = 0; i < np; i++) {
        cres(&TP2, &KR, pa[i], ph[i], &TP1);
        ct_set(&TP1, &TP2, KR.nm);
      }
      csub(&TP2, &TP1, &CBW_Q[j], &KR);
      mag1(CBW_LR[j], &TP2.re, KR.nm);
      mpz_add(CBW_LR[j], CBW_LR[j], CBW_RR[j]);
      mag1(CBW_LI[j], &TP2.im, KR.nm);
      mpz_add(CBW_LI[j], CBW_LI[j], CBW_RI[j]);
      if (!(mpz_cmp(CBW_LR[j], Q->rRp[j]) <= 0 && mpz_cmp(CBW_LI[j], Q->rIp[j]) <= 0)) ok = 0;
    }
  }
  if (UNS) {
    printf("ST UNSURE %s\nEND\n", UNSWHY);
    fflush(stdout);
    return;
  }
  printf("ST OK\nCB %d", ok);
  for (int j = 0; j < NU; j++) {
    putchar(' ');
    put_mpz(stdout, CBW_LR[j]);
  }
  for (int j = 0; j < NU; j++) {
    putchar(' ');
    put_mpz(stdout, CBW_LI[j]);
  }
  printf("\nEND\n");
  fflush(stdout);
}

static void do_stat(void) {
  printf("STAT chain_wide %ld\n", STAT_CHAIN_WIDE);
  fflush(stdout);
}

static void ext_init(void) {
  mpz_init(XZ1);
  mpz_init(XZ2);
  mpz_init(XZ3);
  mpz_init(XZ4);
  mpz_init(XZ5);
  mpz_init(XZE);
  mpz_init(HC0);
  mpz_init(HC1);
  mpz_init(HR0);
  mpz_init(HR1);
  mpz_init(CH_PZ);
  mpz_t *zs[] = {&WZ1, &WZ2, &WZ3, &WZ4, &WZ5, &WZE, &WZT, &WZK, &WZ0};
  for (size_t i = 0; i < sizeof zs / sizeof zs[0]; i++) mpz_init(*zs[i]);
  for (int c = 0; c < 17; c++)
    for (int q = 0; q < 2; q++) {
      mpz_init(FA_HC[c][q]);
      mpz_init(FA_HR[c][q]);
    }
  for (int j = 0; j < NU; j++) {
    mpz_init(CH_RR[j]);
    mpz_init(CH_RI[j]);
  }
  CT *cts[] = {&RQzp, &RQy, &RQt1, &RQt2, &RQt3, &RQd, &SQs, &SQr, &SQzh, &SQzp, &SQy, &SQt, &SQc, &SQd, &SQu, &KPW1, &KPW2,
               &CH_KM, &CH_CST, &TN0, &TN1, &FA_KN, &FA_KD, &FA_KT};
  for (size_t i = 0; i < sizeof cts / sizeof cts[0]; i++) ct_init(cts[i]);
  memset(&KP_FR, 0, sizeof KP_FR);
  memset(&KP_K2, 0, sizeof KP_K2);
  snprintf(KP_FR.name, sizeof KP_FR.name, "chain_fr");
  snprintf(KP_K2.name, sizeof KP_K2.name, "chain_k2");
}
