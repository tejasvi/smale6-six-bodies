// taylor.h : polynomials in three variables of degree up to 9 whose coefficients are whole numbers over 2^64, with an
// error bound (whole numbers too).  A product is cut at the degree, every coefficient is floor(sum / 2^64), the bound
// takes what was cut.  The Lean files do the same integer arithmetic (one packed number a polynomial); here the
// coefficients stand one by one. Products have two ways: sizes below 2^114 and a product of sizes below 2^182 (nearly
// always) go in 128-bit sums, larger ones in 256-bit sums, up to 2^125; errors up to 2^124.  Outside of that the
// program stops.
#pragma once
#include "tubes.h"
#define MD 9
#define NM 220
#define SP 56
static int nm[MD + 2], T1[NM][3], ixm[MD + 1][MD + 1][MD + 1];
static uint8_t dg[NM];
static uint16_t* TG[NM];

struct RP {
  I128 c[NM];
  U128 e, bd;
};  // coefficients, error, sum of the sizes of the coefficients

struct CP {
  RP r, i;
};

#define LS ((U128)1 << 114)
#define LIM ((U128)1 << 125)
#define LE ((U128)1 << 124)

inline void tm_init() {
  static bool ready = false;
  if (ready) return;
  int n = 0;
  for (int d = 0; d <= MD; d++) {
    for (int i = 0; i <= d; i++)
      for (int j = 0; j <= i; j++) {
        T1[n][0] = d - i;
        T1[n][1] = i - j;
        T1[n][2] = j;
        ixm[d - i][i - j][j] = n;
        dg[n] = d;
        n++;
      }
    nm[d] = n;
  }
  for (int i = 0; i < NM; i++) {
    int m = nm[MD - dg[i]];
    TG[i] = (uint16_t*)malloc(2 * m);
    for (int j = 0; j < m; j++) TG[i][j] = ixm[T1[i][0] + T1[j][0]][T1[i][1] + T1[j][1]][T1[i][2] + T1[j][2]];
  }
  ready = true;
}

#define AB(x) ((x) < 0 ? (U128)(-(x)) : (U128)(x))
#define OUT() FAIL("outside the safe range")

struct W256 {
  U128 h, l;
};

inline void wadd(W256& s, U128 a, U128 b) {
  M64 a0 = a, a1 = a >> 64, b0 = b, b1 = b >> 64;
  U128 p = (U128)a0 * b0, q = (U128)a0 * b1, r = (U128)a1 * b0, t = (U128)a1 * b1, m = (p >> 64) + (M64)q + (M64)r,
       l = (m << 64) | (M64)p, h = t + (q >> 64) + (r >> 64) + (m >> 64);
  s.l += l;
  s.h += h + (s.l < l);
}

inline U128 wceil(const W256& s, U128 k) {
  U128 l = s.l + (((U128)1 << 64) - 1), h = s.h + (l < s.l);
  if (h >> 60) OUT();
  return ((h << 64) | (l >> 64)) + k;
}

struct SPL {
  L64 lo[NM], hi[NM];
  int nh, h[NM], nz, z[NM], top;
};  // low 56 bits and the rest; places with a high part; places that are not 0; one more than the last of them

static inline void split(int n, const I128* c, SPL& s) {
  s.nh = s.nz = s.top = 0;
  for (int j = 0; j < n; j++) {
    L64 l = (L64)((M64)c[j] << (64 - SP)) >> (64 - SP), h = (L64)((c[j] - l) >> SP);
    s.lo[j] = l;
    s.hi[j] = h;
    if (h) s.h[s.nh++] = j;
    if (l | h) {
      s.z[s.nz++] = j;
      s.top = j + 1;
    }
  }
}

static void mulp(
    int D, const SPL& x0, const SPL& y0,
    I128* z) {  // floor(sum / 2^64), coefficient by coefficient; the sums are exact, so zeros may be left out
  const bool sw = x0.nz > y0.nz;
  const SPL &x = sw ? y0 : x0, &y = sw ? x0 : y0;
  int n = nm[D];
  I128 p[NM], m[NM], h[NM];
  memset(p, 0, n * sizeof(I128));
  memset(m, 0, n * sizeof(I128));
  memset(h, 0, n * sizeof(I128));
  for (int w = 0; w < x.nz; w++) {
    int i = x.z[w], k = std::min(nm[D - dg[i]], y.top);
    const uint16_t* t = TG[i];
    L64 a = x.lo[i], b = x.hi[i];
    if (a)
      for (int j = 0; j < k; j++) p[t[j]] += (I128)a * y.lo[j];
    if (a)
      for (int q = 0; q < y.nh && y.h[q] < k; q++) m[t[y.h[q]]] += (I128)a * y.hi[y.h[q]];
    if (b) {
      for (int j = 0; j < k; j++) m[t[j]] += (I128)b * y.lo[j];
      for (int q = 0; q < y.nh && y.h[q] < k; q++) h[t[y.h[q]]] += (I128)b * y.hi[y.h[q]];
    }
  }
  for (int j = 0; j < n; j++) z[j] = (I128)((U128)m[j] + ((U128)h[j] << SP) + (U128)(p[j] >> SP)) >> (64 - SP);
}

static void mulbig(int D, const I128* x, const I128* y, I128* z) {  // the same with 256-bit sums
  int n = nm[D];
  W256 s[NM];
  memset(s, 0, n * sizeof(W256));
  for (int i = 0; i < n; i++)
    if (x[i])
      for (int j = 0, k = nm[D - dg[i]]; j < k; j++)
        if (y[j]) {
          W256 p = {0, 0}, &q = s[TG[i][j]];
          wadd(p, AB(x[i]), AB(y[j]));
          if ((x[i] < 0) != (y[j] < 0)) {
            p.l = ~p.l + 1;
            p.h = ~p.h + (p.l == 0);
          }
          q.l += p.l;
          q.h += p.h + (q.l < p.l);
        }
  for (int j = 0; j < n; j++) {
    I128 h = (I128)s[j].h;
    if ((h >> 62) != 0 && (h >> 62) != -1) OUT();
    z[j] = (I128)((U128)h << 64 | s[j].l >> 64);
  }
}

static inline void l1d(int D, const I128* c, U128* d) {
  for (int q = 0, j = 0; q <= D; q++) {
    U128 s = 0;
    for (; j < nm[q]; j++) s += AB(c[j]);
    d[q] = s;
  }
}

static inline U128 l1(int D, const I128* c) {
  U128 s = 0;
  for (int j = 0; j < nm[D]; j++) s += AB(c[j]);
  return s;
}

static void hib(int D, const U128* x, const U128* y, W256& s) {
  U128 t = 0;
  for (int i = 0; i < D; i++) {
    t += y[D - i];
    wadd(s, x[i + 1], t);
  }
}

static void mul(int D, bool ser, const CP& x, const CP& y, CP& z) {  // ser: without errors
  int n = nm[D];
  const RP &a = x.r, &b = x.i, &c = y.r, &d = y.i;
  U128 s = a.bd + b.bd, t = c.bd + d.bd;
  if (s >= LIM || t >= LIM || a.e >= LE || b.e >= LE || c.e >= LE || d.e >= LE || (double)s * (double)t > 2e57) OUT();
  const bool big = s >= LS || t >= LS || (double)s * (double)t > 6e54;
  I128 ab[NM], cd[NM], dc[NM], k1[NM], k2[NM], k3[NM];
  SPL A, B, Qs, AB_, CD_, DC_;
  for (int j = 0; j < n; j++) {
    ab[j] = a.c[j] + b.c[j];
    cd[j] = c.c[j] + d.c[j];
    dc[j] = d.c[j] - c.c[j];
  }
  U128 ere = 0, eim = 0;
  if (!ser) {
    U128 da[MD + 1], db[MD + 1], dc_[MD + 1], dd[MD + 1], na = 0, nb = 0, nc = 0, nd = 0;
    l1d(D, a.c, da);
    l1d(D, b.c, db);
    l1d(D, c.c, dc_);
    l1d(D, d.c, dd);
    for (int q = 0; q <= D; q++) {
      na += da[q];
      nb += db[q];
      nc += dc_[q];
      nd += dd[q];
    }
    W256 u = {0, 0}, v = {0, 0};
    wadd(u, na, c.e);
    wadd(u, nc, a.e);
    wadd(u, nb, d.e);
    wadd(u, nd, b.e);
    wadd(u, a.e, c.e);
    wadd(u, b.e, d.e);
    hib(D, da, dc_, u);
    hib(D, db, dd, u);
    ere = wceil(u, 2 * nm[D]);
    wadd(v, na, d.e);
    wadd(v, nd, a.e);
    wadd(v, nb, c.e);
    wadd(v, nc, b.e);
    wadd(v, a.e, d.e);
    wadd(v, b.e, c.e);
    hib(D, da, dd, v);
    hib(D, db, dc_, v);
    eim = wceil(v, 2 * nm[D]);
  }
  if (big) {
    mulbig(D, c.c, ab, k1);
    mulbig(D, b.c, cd, k2);
    mulbig(D, a.c, dc, k3);
  } else {
    split(n, ab, AB_);
    split(n, cd, CD_);
    split(n, dc, DC_);
    split(n, a.c, A);
    split(n, b.c, B);
    split(n, c.c, Qs);
    mulp(D, Qs, AB_, k1);
    mulp(D, B, CD_, k2);
    mulp(D, A, DC_, k3);
  }
  U128 br = 0, bi = 0;
  for (int j = 0; j < n; j++) {
    I128 u = k1[j] - k2[j], v = k1[j] + k3[j];
    z.r.c[j] = u;
    z.i.c[j] = v;
    br += AB(u);
    bi += AB(v);
  }
  z.r.e = ere;
  z.i.e = eim;
  z.r.bd = br;
  z.i.bd = bi;
  if (br >= LIM || bi >= LIM || ere >= LE || eim >= LE) OUT();
}

static inline void radd(int D, const RP& x, const RP& y, int sg, RP& z) {
  int n = nm[D];
  if (sg > 0)
    for (int j = 0; j < n; j++) z.c[j] = x.c[j] + y.c[j];
  else
    for (int j = 0; j < n; j++) z.c[j] = x.c[j] - y.c[j];
  z.e = x.e + y.e;
  z.bd = x.bd + y.bd;
  if (z.e >= LE || z.bd >= LIM) OUT();
}

static inline void add(int D, const CP& x, const CP& y, int sg, CP& z) {
  radd(D, x.r, y.r, sg, z.r);
  radd(D, x.i, y.i, sg, z.i);
}

static inline void cpy(int D, const RP& x, RP& z) {
  memcpy(z.c, x.c, nm[D] * sizeof(I128));
  z.e = x.e;
  z.bd = x.bd;
}

static inline void cpy(int D, const CP& x, CP& z) {
  if (&x != &z) {
    cpy(D, x.r, z.r);
    cpy(D, x.i, z.i);
  }
}

static inline void rscl(int D, long k, const RP& x, RP& z) {
  int n = nm[D];
  U128 q = k < 0 ? -(U128)k : (U128)k;
  for (int j = 0; j < n; j++) z.c[j] = x.c[j] * k;
  if (q >> 20 || (q && (x.e >= LE / q || x.bd >= LIM / q))) OUT();
  z.e = x.e * q;
  z.bd = x.bd * q;
}

static void kmul(int D, const CP& x, long kr, long ki, CP& z) {
  if (ki == 0) {
    rscl(D, kr, x.r, z.r);
    rscl(D, kr, x.i, z.i);
    return;
  }
  if (kr == 0) {
    RP t;
    rscl(D, ki, x.r, t);
    rscl(D, -ki, x.i, z.r);
    cpy(D, t, z.i);
    return;
  }
  RP a, b, c, d;
  rscl(D, kr, x.r, a);
  rscl(D, ki, x.i, b);
  rscl(D, kr, x.i, c);
  rscl(D, ki, x.r, d);
  radd(D, a, b, -1, z.r);
  radd(D, c, d, 1, z.i);
}

static inline void rzero(int D, RP& z) {
  memset(z.c, 0, nm[D] * sizeof(I128));
  z.e = z.bd = 0;
}

static inline void zero(int D, CP& z) {
  rzero(D, z.r);
  rzero(D, z.i);
}

static inline void rcon(int D, I128 v, RP& z) {
  rzero(D, z);
  z.c[0] = v;
  z.bd = AB(v);
  if (z.bd >= LIM) OUT();
}

static inline void cst(int D, long kr, long ki, CP& z) {
  rcon(D, (I128)kr << 64, z.r);
  rcon(D, (I128)ki << 64, z.i);
}

static inline void rcast(int Ds, int Dd, const RP& x, RP& z) {  // to another degree; what is cut goes to the error
  int a = nm[Ds], b = nm[Dd];
  U128 s = 0;
  if (a <= b) {
    memmove(z.c, x.c, a * sizeof(I128));
    if (b > a) memset(z.c + a, 0, (b - a) * sizeof(I128));
  } else {
    for (int j = b; j < a; j++) s += AB(x.c[j]);
    memmove(z.c, x.c, b * sizeof(I128));
  }
  z.e = x.e + s;
  z.bd = x.bd;
}

static inline void cast(int Ds, int Dd, const CP& x, CP& z) {
  rcast(Ds, Dd, x.r, z.r);
  rcast(Ds, Dd, x.i, z.i);
}

static inline void san(int D, CP& z) {
  z.r.e = z.i.e = 0;
  z.r.bd = l1(D, z.r.c);
  z.i.bd = l1(D, z.i.c);
}

static void plin(int D, I128 c, I128 h, int i, CP& z) {
  zero(D, z);
  U128 b = AB(c) + AB(h);
  z.r.c[0] = c;
  z.r.bd = b;
  if (D == 0) {
    z.r.bd = AB(c);
    z.r.e = AB(h);
  } else z.r.c[1 + i] = h;
  if (b >= LIM) OUT();
}

enum { CD = 6, YD = 3, GR = 9, GM = 6 };  // degrees: centre, inverse, residual, slopes

struct Tube {
  const Prog* P = nullptr;
  I128 pc[3], hh[3];
  vector<CP> V, S;
  vector<uint8_t> H;
  CP X[8], X2[8], Y0[8][8], Y[8][8], Y2[8][8], J[8][8], Jm[8][8], Pr[8][8], Z[8][8], XR[8], YR[8][8], YM[8][8];
  bool jh[8][8];
  U128 A[16], B[16][16];

  Tube() { tm_init(); }

  void use(const Prog& p) {
    P = &p;
    size_t n = p.in.size();
    if (V.size() < n) {
      V.resize(n);
      S.resize(8 * n);
      H.resize(8 * n);
    }
  }

  void pw(int D, bool ser, const CP& x, int b, CP& p) {
    cpy(D, x, p);
    CP t;
    for (int k = 2; k < b; k++) {
      mul(D, ser, p, x, t);
      cpy(D, t, p);
    }
  }  // x^(b - 1)

  void values(int D, bool ser, const CP* X) {
    CP p;
    for (size_t i = 0; i < P->in.size(); i++) {
      const Ins& t = P->in[i];
      CP& z = V[i];
      switch (t.op) {
        case 'v':
          if (t.a < 3) plin(D, pc[t.a], hh[t.a], t.a, z);
          else cpy(D, X[t.a - 3], z);
          break;
        case 'c': cst(D, t.kr, t.ki, z); break;
        case 'a': add(D, V[t.a], V[t.b], 1, z); break;
        case 's': add(D, V[t.a], V[t.b], -1, z); break;
        case 'm': mul(D, ser, V[t.a], V[t.b], z); break;
        case 'k': kmul(D, V[t.a], t.kr, t.ki, z); break;
        default: pw(D, ser, V[t.a], t.b, p); mul(D, ser, p, V[t.a], z);
      }
    }
  }

  void slopes(int D, bool ser, const CP* X) {
    CP p, q, t1, t2;
    for (size_t i = 0; i < P->in.size(); i++) {
      const Ins& t = P->in[i];
      CP &z = V[i], *s = &S[8 * i], *sa = &S[8 * t.a], *sb = &S[8 * t.b];
      uint8_t *h = &H[8 * i], *ha = &H[8 * t.a], *hb = &H[8 * t.b];
      memset(h, 0, 8);
      switch (t.op) {
        case 'v':
          if (t.a < 3) plin(D, pc[t.a], hh[t.a], t.a, z);
          else {
            cpy(D, X[t.a - 3], z);
            h[t.a - 3] = 1;
            cst(D, 1, 0, s[t.a - 3]);
          }
          break;
        case 'c': cst(D, t.kr, t.ki, z); break;
        case 'a':
        case 's': {
          int sg = t.op == 'a' ? 1 : -1;
          add(D, V[t.a], V[t.b], sg, z);
          for (int j = 0; j < 8; j++) {
            if (ha[j] && hb[j]) add(D, sa[j], sb[j], sg, s[j]);
            else if (ha[j]) cpy(D, sa[j], s[j]);
            else if (hb[j]) {
              if (sg > 0) cpy(D, sb[j], s[j]);
              else kmul(D, sb[j], -1, 0, s[j]);
            } else continue;
            h[j] = 1;
          }
          break;
        }
        case 'm':
          mul(D, ser, V[t.a], V[t.b], z);
          for (int j = 0; j < 8; j++) {
            if (ha[j] && hb[j]) {
              mul(D, ser, V[t.a], sb[j], t1);
              mul(D, ser, sa[j], V[t.b], t2);
              add(D, t1, t2, 1, s[j]);
            } else if (hb[j]) mul(D, ser, V[t.a], sb[j], s[j]);
            else if (ha[j]) mul(D, ser, sa[j], V[t.b], s[j]);
            else continue;
            h[j] = 1;
          }
          break;
        case 'k':
          kmul(D, V[t.a], t.kr, t.ki, z);
          for (int j = 0; j < 8; j++)
            if (ha[j]) {
              kmul(D, sa[j], t.kr, t.ki, s[j]);
              h[j] = 1;
            }
          break;
        default:
          pw(D, ser, V[t.a], t.b, p);
          kmul(D, p, t.b, 0, q);
          mul(D, ser, p, V[t.a], z);
          for (int j = 0; j < 8; j++)
            if (ha[j]) {
              mul(D, ser, q, sa[j], s[j]);
              h[j] = 1;
            }
      }
    }
  }

  void matmul(int D, CP (*L)[8], bool (*HL)[8], CP (*M)[8], CP (*O)[8]) {
    CP t;
    for (int i = 0; i < 8; i++)
      for (int j = 0; j < 8; j++) {
        zero(D, O[i][j]);
        for (int l = 0; l < 8; l++)
          if (!HL || HL[i][l]) {
            mul(D, true, L[i][l], M[l][j], t);
            add(D, O[i][j], t, 1, O[i][j]);
          }
      }
  }

  void newton(const I128* pc_, const I128* h_, const I128* x0,
              const I128* y0) {  // the centre polynomials X and the inverse Y; then the residual A
    CP t;
    for (int i = 0; i < 3; i++) {
      pc[i] = pc_[i];
      hh[i] = h_[i];
    }
    for (int a = 0; a < 8; a++) {
      rcon(0, x0[2 * a], X[a].r);
      rcon(0, x0[2 * a + 1], X[a].i);
      for (int b = 0; b < 8; b++) {
        rcon(0, y0[2 * (8 * a + b)], Y0[a][b].r);
        rcon(0, y0[2 * (8 * a + b) + 1], Y0[a][b].i);
      }
    }
    for (int i = 1; i <= CD; i++) {
      for (int a = 0; a < 8; a++) cast(i - 1, i, X[a], X2[a]);
      values(i, true, X2);
      for (int a = 0; a < 8; a++) {
        CP s, y;
        zero(i, s);
        for (int j = 0; j < 8; j++) {
          cast(0, i, Y0[a][j], y);
          mul(i, true, y, V[P->out[j]], t);
          add(i, s, t, 1, s);
        }
        add(i, X2[a], s, -1, X[a]);
      }
    }
    for (int a = 0; a < 8; a++) cast(CD, YD, X[a], X2[a]);
    slopes(YD, true, X2);
    for (int a = 0; a < 8; a++)
      for (int j = 0; j < 8; j++) {
        size_t k = 8 * P->out[a] + j;
        jh[a][j] = H[k];
        if (H[k]) cpy(YD, S[k], J[a][j]);
        cpy(0, Y0[a][j], Y[a][j]);
      }
    for (int cur = 0, m = 0; m < YD; cur = m) {
      m = std::min(2 * m + 1, (int)YD);
      for (int a = 0; a < 8; a++)
        for (int j = 0; j < 8; j++) {
          if (jh[a][j]) cast(YD, m, J[a][j], Jm[a][j]);
          cast(cur, m, Y[a][j], Y2[a][j]);
        }
      matmul(m, Jm, jh, Y2, Pr);
      for (int a = 0; a < 8; a++)
        for (int j = 0; j < 8; j++) {
          cst(m, a == j ? 2 : 0, 0, t);
          add(m, t, Pr[a][j], -1, Z[a][j]);
        }
      matmul(m, Y2, nullptr, Z, Y);
    }
    for (int a = 0; a < 8; a++) {
      cast(CD, GR, X[a], XR[a]);
      san(GR, XR[a]);
      for (int j = 0; j < 8; j++) {
        cast(YD, GR, Y[a][j], YR[a][j]);
        san(GR, YR[a][j]);
      }
    }
    values(GR, false, XR);
    for (int a = 0; a < 8; a++) {
      CP s;
      zero(GR, s);
      for (int j = 0; j < 8; j++) {
        mul(GR, false, YR[a][j], V[P->out[j]], t);
        add(GR, s, t, 1, s);
      }
      A[a] = l1(GR, s.r.c) + s.r.e;
      A[a + 8] = l1(GR, s.i.c) + s.i.e;
    }
    for (int a = 0; a < 8; a++)
      for (int j = 0; j < 8; j++) cast(GR, GM, YR[a][j], YM[a][j]);
  }

  void bounds(const U128* r) {  // B for the radii r (eight real, eight imaginary)
    CP t, U[8];
    for (int a = 0; a < 8; a++) {
      cast(GR, GM, XR[a], U[a]);
      U[a].r.e += r[a];
      U[a].i.e += r[a + 8];
      if (r[a] >= LE || r[a + 8] >= LE) OUT();
    }
    slopes(GM, false, U);
    for (int a = 0; a < 8; a++)
      for (int b = 0; b < 8; b++) {
        CP s;
        cst(GM, a == b, 0, s);
        for (int j = 0; j < 8; j++) {
          size_t k = 8 * P->out[j] + b;
          if (H[k]) {
            mul(GM, false, YM[a][j], S[k], t);
            add(GM, s, t, -1, s);
          }
        }
        U128 u = l1(GM, s.r.c) + s.r.e, v = l1(GM, s.i.c) + s.i.e;
        B[a][b] = B[a + 8][b + 8] = u;
        B[a][b + 8] = B[a + 8][b] = v;
      }
  }
};

// a sum of products as the nearest double (ties to even), as one correctly rounded number
inline double near(const W256& s) {
  U128 h = s.h, l = s.l;
  int e = 0;
  if (!h && !l) return 0;
  while (h) {
    M64 st = (M64)l & 1;
    l = (l >> 1) | (h << 127) | st;
    h >>= 1;
    e++;
  }
  while (l >> 64) {
    l = (l >> 1) | (l & 1);
    e++;
  }
  return ldexp((double)(M64)l, e);
}

inline double near(U128 v) { return near(W256{0, v}); }

inline bool radii(Tube& T, int num, int den, U128* r) {
  for (int a = 0; a < 16; a++) r[a] = 1;
  for (int it = 0; it < 6; it++) {
    T.bounds(r);
    if (it) {
      bool ok = true;
      for (int a = 0; a < 16 && ok; a++) {
        W256 s = {T.A[a] >> 64, T.A[a] << 64}, q = {r[a] >> 64, r[a] << 64};
        for (int b = 0; b < 16; b++) wadd(s, T.B[a][b], r[b]);
        ok = s.h < q.h || (s.h == q.h && s.l < q.l);
      }
      if (ok) return true;
    }
    U128 n[16];
    double A[16];
    for (int a = 0; a < 16; a++) A[a] = near(T.A[a]);
    for (int k = 0; k < 60; k++) {
      for (int a = 0; a < 16; a++) {
        W256 s = {0, 0};
        for (int b = 0; b < 16; b++) wadd(s, T.B[a][b], r[b]);
        double x = num * (A[a] + ldexp(near(s), -64)) / den;
        if (!(x < 1e36)) return false;
        n[a] = (U128)x + 2;
      }
      memcpy(r, n, sizeof n);
    }
    for (int a = 0; a < 16; a++)
      if (r[a] >> 70) return false;
  }
  return false;
}
