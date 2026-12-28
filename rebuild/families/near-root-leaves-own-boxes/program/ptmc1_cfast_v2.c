/* ptmc1_cfast_v2.c: exact integer arithmetic of the tests of a tube on the coefficients themselves.
   A packed polynomial (ptmc1_base_v1: digits of s bits, one per monomial slot) is held here as NK signed 128-bit coefficients (total degree <= d). All sums of
   products are formed modulo 2^192; the callers use a result only when the size guard of the original code holds (true value < 2^183), so they are exact.
   No libc calls except memset / memcpy. Build: gcc -O3 -march=x86-64-v3 -fPIC -shared -o libptmc1cf_v2.so ptmc1_cfast_v2.c (gcc 15.2.0; the .s file beside it is what this line writes) */
#include <stdint.h>
#include <string.h>
typedef __int128 i128; typedef unsigned __int128 u128; typedef int64_t i64; typedef uint64_t u64;
#define MAXNK 512
#define MAXNP 4096
typedef struct { int NK, NP, SC; const int16_t *pidx; const int16_t *keep; } ctx_t;
typedef struct { u128 lo[MAXNP]; i128 hi[MAXNP]; i128 top[MAXNP]; } acc_t;
static __thread acc_t AccR, AccI;
static __thread int big_used;
typedef struct { int n; int16_t ix[MAXNK]; i64 v[MAXNK]; i128 w[MAXNK]; int big; } sp_t;
#define LIM62 ((i128)1 << 62)
#define LIM110 ((i128)1 << 110)
static int sparse(const i128 *p, int NK, sp_t *s) {            /* nonzero coefficients; big = some |c| >= 2^62; returns 1 if some |c| >= 2^110 */
  int n = 0, big = 0;
  for (int i = 0; i < NK; i++) { i128 c = p[i]; if (c == 0) continue; if (c >= LIM62 || c <= -LIM62) { big = 1; if (c >= LIM110 || c <= -LIM110) return 1; } s->ix[n] = (int16_t)i; s->v[n] = (i64)c; s->w[n] = c; n++; }
  s->n = n; s->big = big; return 0;
}
static void clr(const ctx_t *c) { memset(AccR.lo, 0, 16 * c->NP); memset(AccR.hi, 0, 16 * c->NP); memset(AccI.lo, 0, 16 * c->NP); memset(AccI.hi, 0, 16 * c->NP); if (big_used) { memset(AccR.top, 0, 16 * c->NP); memset(AccI.top, 0, 16 * c->NP); big_used = 0; } }
static void addp(const ctx_t *c, acc_t *A, const sp_t *a, const sp_t *b, int neg) {      /* A += (neg ? -1 : 1) a b */
  if (!a->n || !b->n) return;
  if (!a->big && !b->big) {
    for (int i = 0; i < a->n; i++) { const int16_t *r = c->pidx + (size_t)a->ix[i] * c->NK; i64 x = neg ? -a->v[i] : a->v[i];
      for (int j = 0; j < b->n; j++) { int t = r[b->ix[j]]; i128 p = (i128)x * b->v[j]; A->lo[t] += (u64)p; A->hi[t] += (i64)(p >> 64); } }
    return;
  }
  big_used = 1;
  for (int i = 0; i < a->n; i++) { const int16_t *r = c->pidx + (size_t)a->ix[i] * c->NK; i128 x = neg ? -a->w[i] : a->w[i]; u64 xl = (u64)x; i64 xh = (i64)(x >> 64);
    for (int j = 0; j < b->n; j++) { int t = r[b->ix[j]]; i128 y = b->w[j]; u64 yl = (u64)y; i64 yh = (i64)(y >> 64); u128 p = (u128)xl * yl;
      A->lo[t] += (u64)p; A->hi[t] += (i128)(u64)(p >> 64) + (i128)xl * yh + (i128)yl * xh; A->top[t] += (i128)xh * yh; } }
}
static inline void get192(const acc_t *A, int t, u64 d[3], int hastop) {
  u128 lo = A->lo[t]; i128 h = A->hi[t] + (i128)(u64)(lo >> 64); d[0] = (u64)lo; d[1] = (u64)h; d[2] = (u64)(h >> 64) + (hastop ? (u64)A->top[t] : 0);
}
static inline void addabs(u64 S[4], const u64 d[3]) {          /* S += |d| for the signed 192-bit d */
  u64 a = d[0], b = d[1], e = d[2];
  if ((i64)e < 0) { a = ~a; b = ~b; e = ~e; if (++a == 0) if (++b == 0) ++e; }
  u128 c = (u128)S[0] + a; S[0] = (u64)c; c = (u128)S[1] + b + (u64)(c >> 64); S[1] = (u64)c; c = (u128)S[2] + e + (u64)(c >> 64); S[2] = (u64)c; S[3] += (u64)(c >> 64);
}
static inline i128 shr(const u64 d[3], int SC) {               /* floor(d / 2^SC), 0 < SC < 64, low 128 bits */
  u64 r0 = (d[0] >> SC) | (d[1] << (64 - SC)), r1 = (d[1] >> SC) | (d[2] << (64 - SC)); return (i128)(((u128)r1 << 64) | r0);
}
static int cmul(const ctx_t *c, const i128 *a, const i128 *b, i128 *r, u64 K[4], u64 D[4]) {
  static __thread sp_t ar, ai, br, bi; int NK = c->NK;
  if (sparse(a, NK, &ar) || sparse(a + NK, NK, &ai) || sparse(b, NK, &br) || sparse(b + NK, NK, &bi)) return 1;
  clr(c); addp(c, &AccR, &ar, &br, 0); addp(c, &AccR, &ai, &bi, 1); addp(c, &AccI, &ar, &bi, 0); addp(c, &AccI, &ai, &br, 0);
  int ht = big_used; u64 d[3];
  for (int t = 0; t < c->NP; t++) { int k = c->keep[t];
    get192(&AccR, t, d, ht); addabs(k >= 0 ? K : D, d); if (k >= 0) r[k] = shr(d, c->SC);
    get192(&AccI, t, d, ht); addabs(k >= 0 ? K : D, d); if (k >= 0) r[NK + k] = shr(d, c->SC); }
  return 0;
}
static void l1(const i128 *p, int n, u64 S[4]) { for (int i = 0; i < n; i++) { i128 x = p[i]; u128 u = x < 0 ? -(u128)x : (u128)x; u128 c = (u128)S[0] + (u64)u; S[0] = (u64)c; c = (u128)S[1] + (u64)(u >> 64) + (u64)(c >> 64); S[1] = (u64)c; c = (u128)S[2] + (u64)(c >> 64); S[2] = (u64)c; } }
/* programs: op 0 zero, 1 copy (x = source kind 0 fins / 1 pins, y = index), 2 cst (ca, cb), 3 bv (x = kept index), 4 add, 5 sub, 6 neg, 7 mul, 8 smul (ca), 9 rcp (x node, y seed), 10 norm
   node references are absolute, -1 = zero. out: nn x 2 x NK; K, D, N: nn x 4. Returns 0, or 1 + node when a coefficient leaves the safe range. */
int cf_eval(int NK, int NP, const int16_t *pidx, const int16_t *keep, int SC, int nn, const int32_t *op, const int32_t *xa, const int32_t *ya, const i128 *ca, const i128 *cb,
            const i128 *fins, const i128 *pins, const i128 *seeds, i128 *out, u64 *K, u64 *D, u64 *N) {
  ctx_t c = {NK, NP, SC, pidx, keep}; const int W = 2 * NK; static __thread i128 zero[2 * MAXNK], tmp[2 * MAXNK]; const i128 ONE = (i128)1 << SC;
  if (NK > MAXNK || NP > MAXNP) return -1;
  memset(zero, 0, 16 * W); memset(K, 0, 32 * (size_t)nn); memset(D, 0, 32 * (size_t)nn); memset(N, 0, 32 * (size_t)nn);
  for (int i = 0; i < nn; i++) { i128 *r = out + (size_t)i * W; const i128 *x = xa[i] >= 0 && op[i] >= 4 ? out + (size_t)xa[i] * W : zero, *y = ya[i] >= 0 && op[i] >= 4 ? out + (size_t)ya[i] * W : zero;
    switch (op[i]) {
      case 0: memset(r, 0, 16 * W); break;
      case 1: memcpy(r, (xa[i] ? pins : fins) + (size_t)ya[i] * W, 16 * W); break;
      case 2: memset(r, 0, 16 * W); r[0] = ca[i]; r[NK] = cb[i]; break;
      case 3: memset(r, 0, 16 * W); r[xa[i]] = ONE; break;
      case 4: for (int k = 0; k < W; k++) r[k] = x[k] + y[k]; break;
      case 5: for (int k = 0; k < W; k++) r[k] = x[k] - y[k]; break;
      case 6: for (int k = 0; k < W; k++) r[k] = -x[k]; break;
      case 7: if (cmul(&c, x, y, r, K + 4 * i, D + 4 * i)) return 1 + i; break;
      case 8: { i128 q = ca[i]; if (q > ((i128)1 << 15) || q < -((i128)1 << 15)) return 1 + i; for (int k = 0; k < W; k++) r[k] = x[k] * q; break; }
      case 9: { const i128 *s = seeds + (size_t)ya[i] * W; if (cmul(&c, x, s, tmp, K + 4 * i, D + 4 * i)) return 1 + i; tmp[0] = ONE - tmp[0]; l1(tmp, W, N + 4 * i); memcpy(r, s, 16 * W); break; }
      case 10: l1(x, W, N + 4 * i); memcpy(r, x, 16 * W); break;
      default: return 1 + i;
    }
    if (op[i] >= 4) for (int k = 0; k < W; k++) if (r[k] >= LIM110 || r[k] <= -LIM110) return 1 + i;
  }
  return 0;
}
/* l1 norms (all slots) of sum_k Y[i][k] V[k] for V = F, and of sum_k Y[i][k] J[k][j] - (i == j) 2^(2 SC); S: m x (m + 1) x 4 */
int cf_rows(int NK, int NP, const int16_t *pidx, const int16_t *keep, int SC, int m, const i128 *Y, const i128 *F, const i128 *J, u64 *S) {
  ctx_t c = {NK, NP, SC, pidx, keep}; const int W = 2 * NK; static __thread sp_t yr[16], yi[16], br, bi; u64 d[3];
  if (NK > MAXNK || NP > MAXNP || m > 16) return -1;
  memset(S, 0, 32 * (size_t)m * (m + 1));
  for (int i = 0; i < m; i++) {
    for (int k = 0; k < m; k++) if (sparse(Y + (size_t)(i * m + k) * W, NK, &yr[k]) || sparse(Y + (size_t)(i * m + k) * W + NK, NK, &yi[k])) return 1;
    for (int j = -1; j < m; j++) { clr(&c);
      for (int k = 0; k < m; k++) { const i128 *v = j < 0 ? F + (size_t)k * W : J + (size_t)(k * m + j) * W; if (sparse(v, NK, &br) || sparse(v + NK, NK, &bi)) return 1;
        addp(&c, &AccR, &yr[k], &br, 0); addp(&c, &AccR, &yi[k], &bi, 1); addp(&c, &AccI, &yr[k], &bi, 0); addp(&c, &AccI, &yi[k], &br, 0); }
      if (j == i) AccR.hi[0] -= (i128)1 << (2 * SC - 64);
      u64 *s = S + 4 * ((size_t)i * (m + 1) + (j + 1)); int ht = big_used;
      for (int t = 0; t < NP; t++) { get192(&AccR, t, d, ht); addabs(s, d); get192(&AccI, t, d, ht); addabs(s, d); } } }
  return 0;
}
/* packed form with a bias of 2^(s-1) on every slot 0 .. ns-1 (fb = s / 8 bytes per slot) <-> coefficients; map[slot] = kept index or -1 */
int cf_unpack(const uint8_t *b, int ns, int fb, const int16_t *map, i128 *out, int NK) {
  memset(out, 0, 16 * (size_t)NK);
  for (int j = 0; j < ns; j++, b += fb) { u64 w[4] = {0, 0, 0, 0}; memcpy(w, b, fb); int top = fb - 1; ((uint8_t *)w)[top] ^= 0x80;     /* now two's complement of fb bytes */
    if (((uint8_t *)w)[top] & 0x80) for (int q = fb; q < 32; q++) ((uint8_t *)w)[q] = 0xff;
    if (map[j] < 0) { if (w[0] | w[1] | w[2] | w[3]) return 1; continue; }
    i128 v = (i128)(((u128)w[1] << 64) | w[0]); u64 sg = v < 0 ? ~(u64)0 : 0; if (w[2] != sg || w[3] != sg || v >= LIM110 || v <= -LIM110) return 2; out[map[j]] = v; }
  return 0;
}
void cf_pack(const i128 *p, int ns, int fb, const int16_t *map, uint8_t *b) {
  for (int j = 0; j < ns; j++, b += fb) { i128 v = map[j] < 0 ? 0 : p[map[j]]; u64 w[4]; w[0] = (u64)v; w[1] = (u64)(v >> 64); w[2] = w[3] = v < 0 ? ~(u64)0 : 0; ((uint8_t *)w)[fb - 1] ^= 0x80; memcpy(b, w, fb); }
}

/* cf_eval with slots: sl[i] = slot that receives node i, xa / ya = SLOTS of the operands (-1 = zero; op 1: source kind and index; op 3: kept index; op 9: ya = seed index).
   A slot may be the slot of an operand that is not needed later (cmul copies its operands first). out: nslots x 2 x NK. */
int cf_eval2(int NK, int NP, const int16_t *pidx, const int16_t *keep, int SC, int nn, const int32_t *op, const int32_t *xa, const int32_t *ya, const int32_t *sl, const i128 *ca, const i128 *cb,
             const i128 *fins, const i128 *pins, const i128 *seeds, i128 *out, u64 *K, u64 *D, u64 *N) {
  ctx_t c = {NK, NP, SC, pidx, keep}; const int W = 2 * NK; static __thread i128 zero[2 * MAXNK], tmp[2 * MAXNK]; const i128 ONE = (i128)1 << SC;
  if (NK > MAXNK || NP > MAXNP) return -1;
  memset(zero, 0, 16 * W); memset(K, 0, 32 * (size_t)nn); memset(D, 0, 32 * (size_t)nn); memset(N, 0, 32 * (size_t)nn);
  for (int i = 0; i < nn; i++) { i128 *r = out + (size_t)sl[i] * W; const int o = op[i]; const i128 *x = o >= 4 && xa[i] >= 0 ? out + (size_t)xa[i] * W : zero, *y = o >= 4 && o <= 7 && ya[i] >= 0 ? out + (size_t)ya[i] * W : zero;
    switch (o) {
      case 0: memset(r, 0, 16 * W); break;
      case 1: memcpy(r, (xa[i] ? pins : fins) + (size_t)ya[i] * W, 16 * W); break;
      case 2: memset(r, 0, 16 * W); r[0] = ca[i]; r[NK] = cb[i]; break;
      case 3: memset(r, 0, 16 * W); r[xa[i]] = ONE; break;
      case 4: for (int k = 0; k < W; k++) r[k] = x[k] + y[k]; break;
      case 5: for (int k = 0; k < W; k++) r[k] = x[k] - y[k]; break;
      case 6: for (int k = 0; k < W; k++) r[k] = -x[k]; break;
      case 7: if (cmul(&c, x, y, r, K + 4 * (size_t)i, D + 4 * (size_t)i)) return 1 + i; break;
      case 8: { i128 q = ca[i]; if (q > ((i128)1 << 15) || q < -((i128)1 << 15)) return 1 + i; for (int k = 0; k < W; k++) r[k] = x[k] * q; break; }
      case 9: { const i128 *s = seeds + (size_t)ya[i] * W; if (cmul(&c, x, s, tmp, K + 4 * (size_t)i, D + 4 * (size_t)i)) return 1 + i; tmp[0] = ONE - tmp[0]; l1(tmp, W, N + 4 * (size_t)i); memcpy(r, s, 16 * W); break; }
      case 10: l1(x, W, N + 4 * (size_t)i); if (r != x) memmove(r, x, 16 * W); break;
      default: return 1 + i;
    }
    if (o >= 4) for (int k = 0; k < W; k++) if (r[k] >= LIM110 || r[k] <= -LIM110) return 1 + i;
  }
  return 0;
}
