/*


 */
#include "mkcore_v2.c"
typedef __float128 Q; typedef struct { Q r, i; } QC;
typedef union { Q q; struct { u64 lo, hi; } b; } QU;
static inline int qexp(Q x) { QU u; u.q = x; int e = (int)((u.b.hi >> 48) & 0x7fff); return e ? e - 16383 : -20000; }
static inline Q qpow2(int e) { QU u; u.b.lo = 0; u.b.hi = (u64)(e + 16383) << 48; return u.q; }
/* log2 |v|; 0 when v = 0 */
static int lg2(QC v, double *o) { int a = qexp(v.r), b = qexp(v.i), e = a > b ? a : b; if (e < -16000) return 0; Q s = qpow2(-e); double x = (double)(v.r * s), y = (double)(v.i * s); *o = log2(hypot(x, y)) + e; return 1; }
static inline QC qmul(QC a, QC b) { return (QC){a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; }
static inline QC qinv(QC a) { if (a.r == 0 && a.i == 0) return (QC){0, 0}; int p = qexp(a.r), q = qexp(a.i), e = p > q ? p : q; Q s = qpow2(-e), x = a.r * s, y = a.i * s, d = x * x + y * y; return (QC){x / d * s, -y / d * s}; }
static int rnd(double x) { return (int)nearbyint(x); }
/* constant with error 1 (pcstD at e = 80) */
static void c_one(int g, i128 re, i128 im, CT o) { zer(g, o); o[4] = re; o[4 + B[g].nm] = im; o[0] = 1; o[2] = 1; o[1] = iab(re); o[3] = iab(im); if (o[1] >= LIM || o[3] >= LIM) bad = 1; }
/* x -> (2^m / 2^64) x, the product with the constant 2^m (error 1) as x_mul makes it: re = floor(2^m c / 2^64), im = floor(2^m c / 2^64) + floor(2^m (d - c) / 2^64) */
static inline i128 fsh(i128 c, int m) { return m <= 64 ? c >> (64 - m) : c << (m - 64); }
static void p_mul(int g, int m, CT x, CT t) { (void)t; int nm = B[g].nm; if (m > 114) { bad = 1; return; } i128 s2 = x[1] + x[3]; if (s2 >= LIM || (u320)(u128)s2 << (m + 1) >= (u320)1 << 159) { bad = 1; return; }
  i128 *c = x + 4, *d = x + 4 + nm; u128 nc = 0, nd = 0, b0 = 0, b1 = 0, ce = x[0], de = x[2]; for (int i = 0; i < nm; i++) { nc += (u128)iab(c[i]); nd += (u128)iab(d[i]); }
  u320 er = ((u320)ce << m) + nc + nd + ce + de, ei = ((u320)de << m) + nd + nc + de + ce; er = ((er + (((u320)1 << 64) - 1)) >> 64) + 2 * nm; ei = ((ei + (((u320)1 << 64) - 1)) >> 64) + 2 * nm; if (er >= ELIM || ei >= ELIM) { bad = 1; return; }
  for (int i = 0; i < nm; i++) { i128 k1 = fsh(c[i], m), k3 = fsh(d[i] - c[i], m); c[i] = k1; d[i] = k1 + k3; b0 += (u128)iab(k1); b1 += (u128)iab(k1 + k3); } x[0] = (i128)(u128)er; x[1] = b0; x[2] = (i128)(u128)ei; x[3] = b1; }
static void pwx(int g, int n, CT x, CT t) { if (n == 0) return; int q = n / 60, r = n % 60; if (r) p_mul(g, 64 - r, x, t); for (int k = 0; k < q; k++) p_mul(g, 4, x, t); }
static int pwn(int n) { return n == 0 ? 0 : 2 * (n / 60) + (n % 60 ? 2 : 0); }
static void sc2x(int g, int k, CT x, CT t) { if (k > 0) p_mul(g, 64 + k, x, t); else pwx(g, -k, x, t); }
static int sc2n(int k) { return k > 0 ? 2 : pwn(-k); }
static void shl(int g, int k, const i128 *x, CT o) { int n = SZ(g); for (int i = 0; i < 4; i++) if (((u320)(u128)x[i] << k) >= (u320)(u128)(i & 1 ? LIM : (i128)ELIM)) { bad = 1; return; } for (int i = 0; i < n; i++) o[i] = x[i] << k; }
static int blen(u128 x) { int n = 0; while (x) { n++; x >>= 1; } return n; }
/* m9mixr recipOK and crecip: 1 = fine */
static int x_inv(int g, const i128 *z0, CT o, CT w) { int s = SZ(g), nm = B[g].nm, D = g; CT z = w, y = w + s, t = w + 2 * s, c = w + 3 * s; int ns = D <= 1 ? 2 : D <= 3 ? 3 : D <= 7 ? 4 : 5;
  u128 a = iab(z0[4]), b = iab(z0[4 + nm]); int bits = blen(a > b ? a : b), k = 63 - bits; if (k < 0) k = 0; if (k) shl(g, k, z0, z); else cpy(g, z, z0); if (bad) return 0;
  a = iab(z[4]); b = iab(z[4 + nm]); u320 den = (u320)a * a + (u320)b * b; zer(g, y);
  if (den != 0) { u320 p = ((u320)a << 128) / den, q = ((u320)b << 128) / den; if (p >= (u320)(u128)LIM || q >= (u320)(u128)LIM) { bad = 1; return 0; } i128 pr = (i128)(u128)p, qi = (i128)(u128)q; y[4] = z[4] < 0 ? -pr : pr; y[4 + nm] = z[4 + nm] < 0 ? qi : -qi; y[1] = pr; y[3] = qi; }
  zer(g, c); c[4] = (i128)2 << 64; c[1] = c[4];
  for (int it = 0; it < ns && !bad; it++) { x_mul(g, z, y, t, 0); if (bad) return 0; x_add(g, c, t, t, -1); if (bad) return 0; x_mul(g, y, t, y, 0); }
  if (bad) return 0; if (k) { shl(g, k, y, y); if (bad) return 0; }
  x_mul(g, z0, y, t, 1); if (bad) return 0; c[4] = (i128)1 << 64; c[1] = c[4]; x_add(g, c, t, t, -1); if (bad) return 0;
  i128 dl = x_mag(g, t + 4, t[0]) + x_mag(g, t + 4 + nm, t[2]); if (dl >= (i128)1 << 64) return 0;
  i128 my = x_mag(g, y + 4, y[0]) + x_mag(g, y + 4 + nm, y[2]); u128 d = ((u128)1 << 64) - (u128)dl; u320 E = ((u320)(u128)my * (u128)dl + (d - 1)) / d; if (E >= ELIM) { bad = 1; return 0; }
  cpy(g, o, y); o[0] += (i128)(u128)E; o[2] += (i128)(u128)E; if ((u128)o[0] >= ELIM || (u128)o[2] >= ELIM) { bad = 1; return 0; } return 1; }

/* one packed number (as v + offset, little endian, wb bytes a digit) into digits; 0 = fine */
int mk_unpack(int g, int w2, int w3, int wb, const unsigned char *z, i128 *c) { init(); int e = 0;
  for (int cc = 0; cc <= g; cc++) for (int r = 0; r <= g - cc; r++) for (int i = 0; i <= g - r - cc; i++) { const unsigned char *q = z + (size_t)(w2 * r + w3 * cc + i) * wb; unsigned char t[32]; memcpy(t, q, wb); t[wb - 1] ^= 0x80; i128 v; memcpy(&v, t, 16); unsigned char f = v < 0 ? 0xff : 0; for (int j = 16; j < wb; j++) if (t[j] != f) e = 1; if (iab(v) >= LIM) e = 1; c[B[g].off[r][cc] + i] = v; } return e; }
int mk_perm(int g, int *t) { init(); int n = 0; for (int cc = 0; cc <= g; cc++) for (int r = 0; r <= g - cc; r++) for (int i = 0; i <= g - r - cc; i++) { t[3 * n] = i; t[3 * n + 1] = r; t[3 * n + 2] = cc; n++; } return n; }

#define SD 64
/* n0 inputs env (rows of SZ(g) numbers), ns steps: kind 0 = expression code[beg[k]] .. code[beg[k + 1] - 1] (postfix: 0 constant, 1 var, 2 add, 3 sub, 4 mul, 5 neg, 6 conj), 1 = reciprocal of slot x[k];
   cv = constants floor(c 2^64 / 2^80) (re, im), cd = the same as doubles c / 2^80. Out: V = slot values, ex = exponents of all slots, sh = shifts, reg = register of every slot, info = {number of registers, step that failed}. 0 fine, 1 = take the old code, 2 = reciprocal refused */
int mk_vrun2(int mode, int T0, int T1, int g, int n0, int ns, const int *kind, const int *x, const int *beg, const int *op, const int *arg, const i128 *cv, const double *cd, const i128 *env, i128 *V, int *ex, int *sh, int *reg, int *info) {
  init(); bad = 0; int s = SZ(g), nm = B[g].nm, nt = n0 + ns; size_t cap = 16 * (size_t)s * (SD + 8 + n0) + sizeof(QC) * (size_t)(nt + SD) + 6 * (size_t)(nt + 64) + (1 << 16); if (!need(cap)) return 1;
  CT S = mget_((size_t)SD * s * 16), tmp = mget_((size_t)8 * s * 16), IN = mget_((size_t)(n0 + 1) * s * 16); QC *ref = mget_(sizeof(QC) * nt), *qs = mget_(sizeof(QC) * SD); char *rd = mget_(nt + 1), *hv = mget_(n0 + 1), *ra = mget_(nt + 1); if (!S || !tmp || !IN || !ref || !qs || !rd || !hv) return 1; int es[SD], cs[SD];
  Q t64 = qpow2(-64); for (int i = 0; i < n0; i++) { const i128 *e = env + (size_t)i * s; ref[i] = (QC){(Q)e[4] * t64, (Q)e[4 + nm] * t64}; ex[i] = 0; reg[i] = i; hv[i] = 0; } memset(rd, 0, nt); memset(ra, 0, nt);
  /* the reference point */
  for (int k = 0; k < ns; k++) { if (kind[k]) { if (x[k] < 0 || x[k] >= n0 + k) return 1; rd[x[k]] = 1; ra[x[k]] = 1; ref[n0 + k] = qinv(ref[x[k]]); continue; } int p = 0;
    for (int c = beg[k]; c < beg[k + 1]; c++) { int a = arg[c]; if (p >= SD - 1) return 1; switch (op[c]) { case 0: qs[p++] = (QC){cd[2 * a], cd[2 * a + 1]}; break; case 1: if (a < 0 || a >= n0 + k) return 1; rd[a] = 1; qs[p++] = ref[a]; break; case 2: p--; qs[p - 1].r += qs[p].r; qs[p - 1].i += qs[p].i; break;
        case 3: p--; qs[p - 1].r -= qs[p].r; qs[p - 1].i -= qs[p].i; break; case 4: p--; qs[p - 1] = qmul(qs[p - 1], qs[p]); break; case 5: qs[p - 1].r = -qs[p - 1].r; qs[p - 1].i = -qs[p - 1].i; break; default: qs[p - 1].i = -qs[p - 1].i; } } if (p != 1) return 1; ref[n0 + k] = qs[0]; }
  for (int i = 0; i < n0; i++) if (rd[i]) { double l; if (mode < 2 && lg2(ref[i], &l)) ex[i] = -rnd(l) + (mode ? T0 : 0); }
  int nr = n0; info[1] = -1;
  /* exponents, shifts, registers (all steps, whether the values can be made or not) */
  for (int k = 0; k < ns; k++) { int slot = n0 + k; if (kind[k]) { int i = x[k]; ex[slot] = i < n0 ? 0 : -ex[i]; sh[k] = 0; reg[slot] = nr++; continue; } int p = 0;
    for (int c = beg[k]; c < beg[k + 1]; c++) { int a = arg[c]; switch (op[c]) { case 0: es[p] = 0; cs[p++] = 1; break; case 1: es[p] = ex[a]; cs[p++] = a < n0 ? sc2n(ex[a]) : 0; break;
        case 2: case 3: { p--; int d = es[p - 1] - es[p]; cs[p - 1] += cs[p] + 1 + pwn(d < 0 ? -d : d); if (d > 0) es[p - 1] = es[p]; break; } case 4: p--; es[p - 1] += es[p]; cs[p - 1] += cs[p] + 1; break; default: cs[p - 1]++; } }
    int e = es[0], q = 0; double l; if (mode < 2 && lg2(ref[slot], &l)) { q = rnd(l + e) - (mode && !ra[slot] ? T1 : 0); if (q < 0) q = 0; } sh[k] = q; ex[slot] = e - q; int n = cs[0] + pwn(q); if (n == 0) reg[slot] = reg[arg[beg[k]]]; else { nr += n; reg[slot] = nr - 1; } }
  info[0] = nr;
  /* the values */
  for (int k = 0; k < ns; k++) { CT o = V + (size_t)k * s;
    if (kind[k]) { int i = x[k]; const i128 *z = i < n0 ? env + (size_t)i * s : V + (size_t)(i - n0) * s; int ok = x_inv(g, z, o, tmp); if (bad) return 1; if (!ok) { info[1] = k; return 2; } continue; }
    int p = 0;
    for (int c = beg[k]; c < beg[k + 1]; c++) { int a = arg[c]; CT u = S + (size_t)p * s; switch (op[c]) {
        case 0: c_one(g, cv[2 * a], cv[2 * a + 1], u); es[p] = 0; p++; break;
        case 1: if (a < n0) { if (ex[a] == 0) cpy(g, u, env + (size_t)a * s); else { CT w = IN + (size_t)a * s; if (!hv[a]) { cpy(g, w, env + (size_t)a * s); sc2x(g, ex[a], w, tmp); hv[a] = 1; } cpy(g, u, w); } } else cpy(g, u, V + (size_t)(a - n0) * s); es[p] = ex[a]; p++; break;
        case 2: case 3: { p--; CT v = u - s, w = v - s; int d = es[p - 1] - es[p]; if (d > 0) { pwx(g, d, w, tmp); es[p - 1] = es[p]; } else if (d < 0) pwx(g, -d, v, tmp); x_add(g, w, v, w, op[c] == 2 ? 1 : -1); break; }
        case 4: { p--; CT v = u - s, w = v - s; x_mul(g, w, v, w, 1); es[p - 1] += es[p]; break; }
        case 5: { CT v = u - s; x_neg(g, v, v); break; }
        default: { CT v = u - s; for (int i = 0; i < nm; i++) v[4 + nm + i] = -v[4 + nm + i]; } }
      if (bad) return 1; }
    pwx(g, sh[k], S, tmp); if (bad) return 1; cpy(g, o, S); }
  return 0; }
/* of n rows: centre and radii (re, im, rr, ri), and the coefficients as doubles over 2^64 with the error */
void mk_hull(int g, int n, const i128 *V, i128 *H, double *P, double *E) { init(); int s = SZ(g), nm = B[g].nm; for (int k = 0; k < n; k++) { const i128 *x = V + (size_t)k * s; H[4 * k] = x[4]; H[4 * k + 1] = x[4 + nm]; H[4 * k + 2] = x_mag(g, x + 4, x[0]) - iab(x[4]); H[4 * k + 3] = x_mag(g, x + 4 + nm, x[2]) - iab(x[4 + nm]);
    double *p = P + (size_t)k * 2 * nm; for (int i = 0; i < 2 * nm; i++) p[i] = (double)x[4 + i] * 0x1p-64; E[k] = (double)(x[0] + x[2]) * 0x1p-64; } }
/* a row of degree gs as a row of degree gd (pcast) */
int mk_cast(int gs, int gd, const i128 *x, i128 *o) { init(); bad = 0; x_cast(gs, gd, x, o); return bad; }
int mk_sz(int g) { init(); return SZ(g); }
