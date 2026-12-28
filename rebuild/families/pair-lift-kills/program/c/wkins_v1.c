/*

 */
#include "mkcore_v2.c"
#define NL 6
#define NM 120
typedef signed _BitInt(384) S384; typedef unsigned _BitInt(384) V; typedef unsigned _BitInt(768) U;
typedef struct { V e[2], b[2]; int n; i64 c[2][NL][NM]; } WD;
static int wb_; static int NMG;
#define ELM ((V)1 << 330)
static inline i64 bal(i128 *v) { i64 l = (i64)((u64)*v << 8) >> 8; *v = (*v - l) >> 56; return l; }
static void wnorm(WD *o, int n) { int nm = NMG; if (n > NL) n = NL; int top = 0; for (int p = 0; p < 2; p++) for (int i = 0; i < nm; i++) { i128 v = 0; int k; for (k = 0; k < n; k++) { v += o->c[p][k][i]; i64 l = bal(&v); o->c[p][k][i] = l; if (l && k > top) top = k; } for (; k < NL; k++) { i64 l = bal(&v); o->c[p][k][i] = l; if (l && k > top) top = k; if (!v) { for (k++; k < NL; k++) o->c[p][k][i] = 0; break; } } if (v) wb_ = 1; } o->n = top + 1; }
static void wzero(WD *o) { memset(o, 0, sizeof *o); o->n = 1; }
static void wset(WD *o, int p, int i, S384 x) { for (int k = 0; k < NL; k++) { i64 l = (i64)((u64)(unsigned _BitInt(384))x << 8) >> 8; o->c[p][k][i] = l; x = (x - l) >> 56; if (l && k + 1 > o->n) o->n = k + 1; } if (x) wb_ = 1; }
static S384 wget(const WD *o, int p, int i) { S384 x = 0; for (int k = o->n - 1; k >= 0; k--) x = (x << 56) + o->c[p][k][i]; return x; }
static V vabs(S384 x) { return x < 0 ? (V)-x : (V)x; }
static void wcst(WD *o, S384 re, S384 im) { wzero(o); wset(o, 0, 0, re); wset(o, 1, 0, im); o->b[0] = vabs(re); o->b[1] = vabs(im); }
static inline void wlim(const WD *o) { if (o->e[0] >= ELM || o->e[1] >= ELM || o->b[0] >= ELM || o->b[1] >= ELM) wb_ = 1; }
static void wadd(const WD *x, const WD *y, WD *o, int s) { int n = x->n > y->n ? x->n : y->n, nm = NMG; for (int p = 0; p < 2; p++) { o->e[p] = x->e[p] + y->e[p]; o->b[p] = x->b[p] + y->b[p]; for (int k = 0; k < n; k++) for (int i = 0; i < nm; i++) o->c[p][k][i] = x->c[p][k][i] + s * y->c[p][k][i]; } wnorm(o, n); wlim(o); }
static void wneg(WD *o, int p) { for (int k = 0; k < NL; k++) for (int i = 0; i < NMG; i++) o->c[p][k][i] = -o->c[p][k][i]; }
/* sums of |digit| by degree: N[0 .. g], total */
static void wnor(int g, const WD *x, int p, V *N, V *tot) { const Bas *b = &B[g]; i128 S[GM + 1][NL] = {0}; for (int i = 0; i < b->nm; i++) { int k = x->n - 1; while (k > 0 && !x->c[p][k][i]) k--; int s = x->c[p][k][i] < 0; for (; k >= 0; k--) S[b->deg[i]][k] += s ? -x->c[p][k][i] : x->c[p][k][i]; }
  V t = 0; for (int d = 0; d <= g; d++) { S384 v = 0; for (int k = x->n - 1; k >= 0; k--) v = (v << 56) + S[d][k]; N[d] = (V)v; t += N[d]; } *tot = t; }
static V wmag(int g, const WD *x, int p) { V N[GM + 1], t; wnor(g, x, p, N, &t); return t + x->e[p]; }
static void conv(const Bas *q, const i64 *x, const i64 *y, i128 *S) { for (int k = 0; k < q->np; k++) { const RP *p = &q->p[k]; const i64 *y2 = y + p->s2; int n1 = p->l1 < p->lt ? p->l1 : p->lt; for (int i = 0; i < n1; i++) { i64 a = x[p->s1 + i]; if (!a) continue; int m = p->lt - i; if (m > p->l2) m = p->l2; i128 *s = S + p->st + i; for (int j = 0; j < m; j++) s[j] += (i128)a * y2[j]; } } }
/* floor(x y / 2^128) for polynomials with nx and ny limbs */
static void kept(int g, int nx, const i64 (*x)[NM], int ny, const i64 (*y)[NM], i64 (*o)[NM]) { const Bas *q = &B[g]; int nm = q->nm, nc = nx + ny - 1; static i128 S[2 * NL][NM]; memset(S, 0, sizeof S); for (int a = 0; a < nx; a++) for (int b = 0; b < ny; b++) conv(q, x[a], y[b], S[a + b]);
  for (int i = 0; i < nm; i++) { i128 v = S[0][i] >> 56; v = (v + S[1][i]) >> 56; v = (v + S[2][i]) >> 16; for (int k = 0; k < NL; k++) { if (k + 3 < nc) v += (S[k + 3][i] & 0xffff) << 40; if (k > 0 && k + 2 < nc) v += S[k + 2][i] >> 16; o[k][i] = bal(&v); } if (v) wb_ = 1; if (nc > NL + 2 && (S[NL + 2][i] >> 16)) wb_ = 1; for (int k = NL + 3; k < nc; k++) if (S[k][i]) wb_ = 1; } }
static int nlim(const i64 (*x)[NM], int nm) { for (int k = NL - 1; k > 0; k--) for (int i = 0; i < nm; i++) if (x[k][i]) return k + 1; return 1; }
static void nrm(i64 (*x)[NM], int n, int nm) { for (int i = 0; i < nm; i++) { i128 v = 0; for (int k = 0; k < NL; k++) { if (k < n) v += x[k][i]; x[k][i] = bal(&v); } if (v) wb_ = 1; } }
static U whi(int g, const V *Nx, const V *Ny) { U s = 0; V t = 0; for (int i = 0; i < g; i++) { t += Ny[g - i]; s += (U)Nx[i + 1] * t; } return s; }
static void wmul(int g, const WD *x, const WD *y, WD *o, int err) { static i64 T[3][NL][NM], K[3][NL][NM]; int nm = NMG, nx = x->n, ny = y->n;
  if (((U)(x->b[0] + x->b[1]) * (y->b[0] + y->b[1])) >> 510) { wb_ = 1; return; }
  for (int k = 0; k < NL; k++) for (int i = 0; i < nm; i++) { T[0][k][i] = k < nx ? x->c[0][k][i] + x->c[1][k][i] : 0; T[1][k][i] = k < ny ? y->c[0][k][i] + y->c[1][k][i] : 0; T[2][k][i] = k < ny ? y->c[1][k][i] - y->c[0][k][i] : 0; } nrm(T[0], nx, nm); nrm(T[1], ny, nm); nrm(T[2], ny, nm);
  kept(g, ny, y->c[0], nlim(T[0], nm), T[0], K[0]); kept(g, nx, x->c[1], nlim(T[1], nm), T[1], K[1]); kept(g, nx, x->c[0], nlim(T[2], nm), T[2], K[2]);
  V e0 = 0, e1 = 0; if (err) { V Na[GM + 1], Nb[GM + 1], Nc[GM + 1], Nd[GM + 1], na, nb, nc, nd, ae = x->e[0], be = x->e[1], ce = y->e[0], de = y->e[1]; wnor(g, x, 0, Na, &na); wnor(g, x, 1, Nb, &nb); wnor(g, y, 0, Nc, &nc); wnor(g, y, 1, Nd, &nd);
    U er = (U)na * ce + (U)nc * ae + (U)nb * de + (U)nd * be + (U)ae * ce + (U)be * de + whi(g, Na, Nc) + whi(g, Nb, Nd), ei = (U)na * de + (U)nd * ae + (U)nb * ce + (U)nc * be + (U)ae * de + (U)be * ce + whi(g, Na, Nd) + whi(g, Nb, Nc);
    er = ((er + (((U)1 << 128) - 1)) >> 128) + 2 * nm; ei = ((ei + (((U)1 << 128) - 1)) >> 128) + 2 * nm; if (er >= ELM || ei >= ELM) { wb_ = 1; return; } e0 = (V)er; e1 = (V)ei; }
  for (int k = 0; k < NL; k++) for (int i = 0; i < nm; i++) { i64 a = K[0][k][i]; o->c[0][k][i] = a - K[1][k][i]; o->c[1][k][i] = a + K[2][k][i]; } wnorm(o, NL); o->e[0] = e0; o->e[1] = e1; V N[GM + 1]; wnor(g, o, 0, N, &o->b[0]); wnor(g, o, 1, N, &o->b[1]); wlim(o); }
/* product with the constant 2^m (as a full product: exact constant, so only the rounding of the second factor); limbs shifted by 128 - m bits downwards */
static void sfl(const i64 (*x)[NM], int n, int s, int nm, i64 (*o)[NM]) { int q = s / 56, r = s % 56; i64 mk = ((i64)1 << r) - 1; for (int i = 0; i < nm; i++) { i128 v = 0; for (int k = 0; k < q; k++) v = (v + (k < n ? x[k][i] : 0)) >> 56; v = (v + (q < n ? x[q][i] : 0)) >> r; for (int k = 0; k < NL; k++) { i64 w = k + 1 + q < n ? x[k + 1 + q][i] : 0; if (k > 0) v += (k + q < n ? x[k + q][i] : 0) >> r; v += (i128)(w & mk) << (56 - r); o[k][i] = bal(&v); } if (v) wb_ = 1; } }
static void shu(i64 (*x)[NM], int s, int nm) { int q = s / 56, r = s % 56; for (int i = 0; i < nm; i++) { for (int k = NL - 1; k >= NL - q && k >= 0; k--) if (x[k][i]) wb_ = 1; i128 v = 0; i64 t[NL]; for (int k = 0; k < NL; k++) t[k] = k >= q ? x[k - q][i] : 0; for (int k = 0; k < NL; k++) { v += (i128)t[k] << r; x[k][i] = bal(&v); } if (v) wb_ = 1; } }
static void wp2(int g, int m, WD *x) { int nm = NMG; static i64 D[NL][NM], K1[NL][NM], K3[NL][NM]; if ((U)(x->b[0] + x->b[1]) << (m + 1) >> 511) { wb_ = 1; return; }
  for (int k = 0; k < NL; k++) for (int i = 0; i < nm; i++) { D[k][i] = x->c[1][k][i] - x->c[0][k][i]; } nrm(D, NL, nm);
  if (m <= 128) { sfl(x->c[0], x->n, 128 - m, nm, K1); sfl(D, nlim(D, nm), 128 - m, nm, K3); } else { memcpy(K1, x->c[0], sizeof K1); memcpy(K3, D, sizeof K3); shu(K1, m - 128, nm); shu(K3, m - 128, nm); }
  U er = (((U)x->e[0] << m) + (((U)1 << 128) - 1)) >> 128, ei = (((U)x->e[1] << m) + (((U)1 << 128) - 1)) >> 128; er += 2 * nm; ei += 2 * nm; if (er >= ELM || ei >= ELM) { wb_ = 1; return; }
  for (int k = 0; k < NL; k++) for (int i = 0; i < nm; i++) { x->c[0][k][i] = K1[k][i]; x->c[1][k][i] = K1[k][i] + K3[k][i]; } wnorm(x, NL); x->e[0] = (V)er; x->e[1] = (V)ei; V N[GM + 1]; wnor(g, x, 0, N, &x->b[0]); wnor(g, x, 1, N, &x->b[1]); wlim(x); }
static void wpw(int g, int n, WD *x) { if (n == 0) return; int q = n / 60, r = n % 60; if (r) wp2(g, 128 - r, x); for (int k = 0; k < q; k++) wp2(g, 68, x); }
static int pwn(int n) { return n == 0 ? 0 : 2 * (n / 60) + (n % 60 ? 2 : 0); }
static int sc2n(int k) { return k > 0 ? 2 : pwn(-k); }
static void wsc2(int g, int k, WD *x) { if (k > 0) wp2(g, 128 + k, x); else wpw(g, -k, x); }
static int vbl(V x) { u64 w[6]; memcpy(w, &x, 48); for (int i = 5; i >= 0; i--) if (w[i]) return 64 * i + 64 - __builtin_clzll(w[i]); return 0; }
static void wscl(WD *x, int k) { for (int p = 0; p < 2; p++) { if (vbl(x->e[p]) + k > 330 || vbl(x->b[p]) + k > 330) { wb_ = 1; return; } x->e[p] <<= k; x->b[p] <<= k; shu(x->c[p], k, NMG); } x->n = nlim(x->c[0], NMG); int m = nlim(x->c[1], NMG); if (m > x->n) x->n = m; }
/* recipOK and crecip: 1 fine, 0 refused */
static int winv(int g, const WD *z0, WD *o, WD *w) { int D = g, ns = D <= 1 ? 2 : D <= 3 ? 3 : D <= 7 ? 4 : 5; WD *z = w, *y = w + 1, *t = w + 2, *c = w + 3; V a = vabs(wget(z0, 0, 0)), b = vabs(wget(z0, 1, 0)); int bits = vbl(a > b ? a : b), k = 127 - bits; if (k < 0) k = 0; *z = *z0; if (k) wscl(z, k); if (wb_) return 0;
  S384 zr = wget(z, 0, 0), zi = wget(z, 1, 0); a = vabs(zr); b = vabs(zi); U den = (U)a * a + (U)b * b; wzero(y); if (den != 0) { U p = ((U)a << 256) / den, q = ((U)b << 256) / den; if (p >= ELM || q >= ELM) { wb_ = 1; return 0; } S384 pr = (S384)p, qi = (S384)q; wcst(y, zr < 0 ? -pr : pr, zi < 0 ? qi : -qi); }
  wcst(c, (S384)2 << 128, 0); for (int it = 0; it < ns; it++) { wmul(g, z, y, t, 0); if (wb_) return 0; wadd(c, t, t, -1); if (wb_) return 0; static WD u; wmul(g, y, t, &u, 0); if (wb_) return 0; *y = u; }
  if (k) wscl(y, k); if (wb_) return 0; wmul(g, z0, y, t, 1); if (wb_) return 0; wcst(c, (S384)1 << 128, 0); wadd(c, t, t, -1); if (wb_) return 0; V dl = wmag(g, t, 0) + wmag(g, t, 1); if (dl >= (V)1 << 128) return 0;
  V my = wmag(g, y, 0) + wmag(g, y, 1), d = ((V)1 << 128) - dl; U E = ((U)my * dl + (d - 1)) / d; if (E >= ELM) { wb_ = 1; return 0; } *o = *y; o->e[0] += (V)E; o->e[1] += (V)E; wlim(o); return 1; }

/* reference values: complex numbers with 420 bits */
typedef signed _BitInt(448) S448; typedef signed _BitInt(960) S960; typedef unsigned _BitInt(960) U960;
typedef struct { S448 m; int e; } BF; typedef struct { BF r, i; } BC;
static int bl9(U960 x) { u64 w[15]; memcpy(w, &x, 120); for (int i = 14; i >= 0; i--) if (w[i]) return 64 * i + 64 - __builtin_clzll(w[i]); return 0; }
static BF bnm(S960 x, int e) { int n = bl9(x < 0 ? (U960)-x : (U960)x); if (n > 420) { x >>= n - 420; e += n - 420; } if (n == 0) e = 0; return (BF){(S448)x, e}; }
/* gcc 15.2 -O1 and higher makes wrong code for ((S960)a << d) + b with a, b of 448 bits: the shift is done word by word here */
static S960 xshl(S448 a, int d) { u64 w[15], o[15]; memcpy(w, &a, 56); u64 f = w[6] >> 63 ? ~(u64)0 : 0; for (int i = 7; i < 15; i++) w[i] = f; int q = d / 64, r = d % 64; for (int i = 14; i >= 0; i--) { u64 h = i - q >= 0 ? w[i - q] : 0, l = i - q - 1 >= 0 ? w[i - q - 1] : 0; o[i] = r ? h << r | l >> (64 - r) : h; } S960 x; memcpy(&x, o, 120); return x; }
static BF bmul(BF a, BF b) { return bnm((S960)a.m * b.m, a.e + b.e); }
static BF badd(BF a, BF b, int s) { if (b.m == 0) return a; if (s < 0) b.m = -b.m; if (a.m == 0) return b; if (a.e < b.e) { BF t = a; a = b; b = t; } int d = a.e - b.e; if (d > 500) { int k = 424 - bl9(a.m < 0 ? (U960)-(S960)a.m : (U960)a.m); { S960 t = xshl(a.m, k); memcpy(&a.m, &t, 56); } a.e -= k; d = a.e - b.e; if (d > 500) return a; } S960 u = xshl(a.m, d), v = xshl(b.m, 0); return bnm(u + v, b.e); }
static BC cmul_(BC a, BC b) { return (BC){badd(bmul(a.r, b.r), bmul(a.i, b.i), -1), badd(bmul(a.r, b.i), bmul(a.i, b.r), 1)}; }
static BF binv(BF d) { int n = bl9((U960)d.m); S960 q = ((S960)1 << (n + 430)) / d.m; return bnm(q, -d.e - n - 430); }
static BC cinv_(BC a) { if (a.r.m == 0 && a.i.m == 0) return a; BF d = binv(badd(bmul(a.r, a.r), bmul(a.i, a.i), 1)); BF i = bmul(a.i, d); i.m = -i.m; return (BC){bmul(a.r, d), i}; }
static double bdb(BF a, int *e) { if (a.m == 0) { *e = -1000000; return 0; } S448 m = a.m < 0 ? -a.m : a.m; int n = bl9((U960)m), s = n > 64 ? n - 64 : 0; u64 h = (u64)(unsigned _BitInt(448))(m >> s); *e = a.e + s; return (double)h; }
static int blg(BC v, double *o) { int p, q; double x = bdb(v.r, &p), y = bdb(v.i, &q); if (x == 0 && y == 0) return 0; int e = p + (x ? 64 : -100000) > q + (y ? 64 : -100000) ? p : q; x = x ? ldexp(x, p - e) : 0; y = y ? ldexp(y, q - e) : 0; *o = log2(hypot(x, y)) + e; return 1; }
static int rnd(double x) { return (int)nearbyint(x); }
#define SD 40
/* arguments as mk_vrun2 of vkins_v2.c; env = rows of the narrow environment (S = 64, 128 bit numbers), brought to S = 128 here; cr = constants c (c / 2^80) as 128 bit pairs (low, high words: 256 bits each);
   want / nw = slots whose hull is asked, H = 5 numbers of 384 bits each (cr, ci, rr, ri) */
int mk_wrun(int mode, int T0, int T1, int g, int n0, int ns, const int *kind, const int *x, const int *beg, const int *op, const int *arg, const signed _BitInt(256) *cc, const i128 *env, int *ex, int *sh, int *reg, int *info, int nw, const int *want, S384 *H) {
  init(); wb_ = 0; if (g > 7) return 1; NMG = B[g].nm; int nm = NMG, s = 4 + 2 * nm, nt = n0 + ns; size_t cap = sizeof(WD) * (size_t)(nt + SD + n0 + 8) + sizeof(BC) * (size_t)(nt + SD) + 4 * (size_t)(nt + 64) + (1 << 16); static char *mem; static size_t mc; if (mc < cap) { free(mem); mem = aligned_alloc(64, (cap + 63) & ~(size_t)63); mc = mem ? cap : 0; } if (!mem) return 1;
  WD *V_ = (WD *)mem, *S = V_ + nt, *IN = S + SD, *tmp = IN + n0; BC *ref = (BC *)(tmp + 8), *qs = ref + nt; char *rd = (char *)(qs + SD), *ra = rd + nt, *hv = ra + nt; memset(rd, 0, nt); memset(ra, 0, nt); memset(hv, 0, n0); int es[SD], cs[SD];
  for (int i = 0; i < n0; i++) { const i128 *e = env + (size_t)i * s; WD *w = V_ + i; wzero(w); for (int p = 0; p < 2; p++) { w->e[p] = (V)(u128)e[2 * p] << 64; w->b[p] = (V)(u128)e[2 * p + 1] << 64; for (int k = 0; k < nm; k++) wset(w, p, k, (S384)e[4 + p * nm + k] << 64); } ref[i] = (BC){bnm(e[4], -64), bnm(e[4 + nm], -64)}; ex[i] = 0; reg[i] = i; }
  for (int k = 0; k < ns; k++) { if (kind[k]) { if (x[k] < 0 || x[k] >= n0 + k) return 1; rd[x[k]] = ra[x[k]] = 1; ref[n0 + k] = cinv_(ref[x[k]]); continue; } int p = 0;
    for (int c = beg[k]; c < beg[k + 1]; c++) { int a = arg[c]; if (p >= SD - 1) return 1; switch (op[c]) { case 0: qs[p++] = (BC){bnm(cc[2 * a], -80), bnm(cc[2 * a + 1], -80)}; break; case 1: if (a < 0 || a >= n0 + k) return 1; rd[a] = 1; qs[p++] = ref[a]; break;
        case 2: case 3: p--; qs[p - 1].r = badd(qs[p - 1].r, qs[p].r, op[c] == 2 ? 1 : -1); qs[p - 1].i = badd(qs[p - 1].i, qs[p].i, op[c] == 2 ? 1 : -1); break; case 4: p--; qs[p - 1] = cmul_(qs[p - 1], qs[p]); break; case 5: qs[p - 1].r.m = -qs[p - 1].r.m; qs[p - 1].i.m = -qs[p - 1].i.m; break; default: qs[p - 1].i.m = -qs[p - 1].i.m; } } if (p != 1) return 1; ref[n0 + k] = qs[0]; }
  for (int i = 0; i < n0; i++) if (rd[i]) { double l; if (mode < 2 && blg(ref[i], &l)) ex[i] = -rnd(l) + (mode ? T0 : 0); }
  int nr = n0; info[1] = -1;
  for (int k = 0; k < ns; k++) { int slot = n0 + k; if (kind[k]) { int i = x[k]; ex[slot] = i < n0 ? 0 : -ex[i]; sh[k] = 0; reg[slot] = nr++; continue; } int p = 0;
    for (int c = beg[k]; c < beg[k + 1]; c++) { int a = arg[c]; switch (op[c]) { case 0: es[p] = 0; cs[p++] = 1; break; case 1: es[p] = ex[a]; cs[p++] = a < n0 ? sc2n(ex[a]) : 0; break;
        case 2: case 3: { p--; int d = es[p - 1] - es[p]; cs[p - 1] += cs[p] + 1 + pwn(d < 0 ? -d : d); if (d > 0) es[p - 1] = es[p]; break; } case 4: p--; es[p - 1] += es[p]; cs[p - 1] += cs[p] + 1; break; default: cs[p - 1]++; } }
    int e = es[0], q = 0; double l; if (mode < 2 && blg(ref[slot], &l)) { q = rnd(l + e) - (mode && !ra[slot] ? T1 : 0); if (q < 0) q = 0; } sh[k] = q; ex[slot] = e - q; int n = cs[0] + pwn(q); if (n == 0) reg[slot] = reg[arg[beg[k]]]; else { nr += n; reg[slot] = nr - 1; } }
  info[0] = nr;
  for (int k = 0; k < ns; k++) { WD *o = V_ + n0 + k; if (kind[k]) { int ok = winv(g, V_ + x[k], o, tmp); if (wb_) return 1; if (!ok) { info[1] = k; return 2; } continue; } int p = 0;
    for (int c = beg[k]; c < beg[k + 1]; c++) { int a = arg[c]; WD *u = S + p; switch (op[c]) { case 0: wcst(u, (S384)cc[2 * a] << 48, (S384)cc[2 * a + 1] << 48); wlim(u); es[p] = 0; p++; break;
        case 1: if (a < n0 && ex[a] != 0) { if (!hv[a]) { IN[a] = V_[a]; wsc2(g, ex[a], IN + a); hv[a] = 1; } *u = IN[a]; } else *u = V_[a]; es[p] = ex[a]; p++; break;
        case 2: case 3: { p--; WD *v = u - 1, *w = v - 1; int d = es[p - 1] - es[p]; if (d > 0) { wpw(g, d, w); es[p - 1] = es[p]; } else if (d < 0) wpw(g, -d, v); if (wb_) return 1; wadd(w, v, w, op[c] == 2 ? 1 : -1); break; }
        case 4: { p--; WD *v = u - 1, *w = v - 1; wmul(g, w, v, tmp + 7, 1); *w = tmp[7]; es[p - 1] += es[p]; break; } case 5: wneg(u - 1, 0); wneg(u - 1, 1); break; default: wneg(u - 1, 1); } if (wb_) return 1; }
    wpw(g, sh[k], S); if (wb_) return 1; *o = *S; }
  for (int i = 0; i < nw; i++) { const WD *o = V_ + want[i]; S384 a = wget(o, 0, 0), b = wget(o, 1, 0); H[4 * i] = a; H[4 * i + 1] = b; H[4 * i + 2] = (S384)(wmag(g, o, 0) - vabs(a)); H[4 * i + 3] = (S384)(wmag(g, o, 1) - vabs(b)); }
  return 0; }
