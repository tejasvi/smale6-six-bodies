/*

 */
#include <stdint.h>
#include <string.h>
typedef __int128 i128;
typedef signed _BitInt(256) s256;
typedef unsigned _BitInt(256) u256;
typedef signed _BitInt(512) s512;
typedef unsigned _BitInt(1024) u1024;
#define DMX 12
#define NMX 455
#define NP 18600
#define NL 4
static const int WT[13][2] = {{2, 3}, {3, 5}, {9, 13}, {19, 25}, {22, 36}, {41, 57}, {51, 71}, {78, 100}, {92, 118}, {114, 162}, {166, 196}, {221, 255}, {221, 261}};
static int inited, NMON[DMX + 1], MONT[NMX][3], MDEG[NMX], PSTD[DMX + 1][NMX + 1];
static short MIDX[DMX + 1][DMX + 1][DMX + 1], PA[DMX + 1][NP], PB[DMX + 1][NP];
static unsigned char USED[DMX + 1][4000];
static void init(void) {
  int n = 0;
  for (int d = 0; d <= DMX; d++) {
    for (int i = 0; i <= d; i++) for (int j = 0; j <= i; j++) { MONT[n][0] = d - i; MONT[n][1] = i - j; MONT[n][2] = j; MDEG[n] = d; MIDX[d - i][i - j][j] = (short)n; n++; }
    NMON[d] = n;
  }
  for (int D = 0; D <= DMX; D++) {
    int p = 0;
    for (int u = 0; u < NMON[D]; u++) {
      PSTD[D][u] = p; int *m = MONT[u];
      for (int x = 0; x <= m[0]; x++) for (int y = 0; y <= m[1]; y++) for (int z = 0; z <= m[2]; z++) { PA[D][p] = MIDX[x][y][z]; PB[D][p] = MIDX[m[0] - x][m[1] - y][m[2] - z]; p++; }
      USED[D][m[0] + WT[D][0] * m[1] + WT[D][1] * m[2]] = 1;
    }
    PSTD[D][NMON[D]] = p;
  }
  inited = 1;
}
static u256 absi(s256 v) { return v < 0 ? (u256)(-v) : (u256)v; }
static int big(s256 v) { return (absi(v) >> 222) != 0; }
static int unpack(s256 *c, const unsigned char *p, int D, int wb) {
  int nin = D * WT[D][1] + 1; unsigned char z0[256]; memset(z0, 0, 256); z0[wb - 1] = 0x80;
  for (int s = 0; s < nin; s++) if (!USED[D][s] && memcmp(p + (long)wb * s, z0, (size_t)wb)) return 1;
  for (int k = 0; k < NMON[D]; k++) {
    const unsigned char *q = p + (long)wb * (MONT[k][0] + WT[D][0] * MONT[k][1] + WT[D][1] * MONT[k][2]);
    u256 lo = 0; memcpy(&lo, q, 32); s256 v = (s256)lo; unsigned char f = v < 0 ? 0xFF : 0;
    for (int j = 32; j < wb - 1; j++) if (q[j] != f) return 1;
    if (q[wb - 1] != (v < 0 ? 0x7F : 0x80) || big(v)) return 1;
    c[k] = v;
  }
  return 0;
}
static int pack(unsigned char *p, const s256 *c, int D, int wb, u256 *bd) {
  int nin = D * WT[D][1] + 1; memset(p, 0, (size_t)wb * nin); for (int s = 0; s < nin; s++) p[(long)wb * s + wb - 1] = 0x80;
  *bd = 0;
  for (int k = 0; k < NMON[D]; k++) {
    if (big(c[k])) return 1;
    *bd += absi(c[k]);
    unsigned char *q = p + (long)wb * (MONT[k][0] + WT[D][0] * MONT[k][1] + WT[D][1] * MONT[k][2]);
    u256 lo = (u256)c[k]; memcpy(q, &lo, 32);
    if (c[k] < 0) { for (int j = 32; j < wb - 1; j++) q[j] = 0xFF; q[wb - 1] = 0x7F; }
  }
  return 0;
}
static int limbs(int64_t L[NL + 1][NMX], const s256 *c, int nm) { /* c = sum L[i] 2^(56 i), |L[i]| <= 2^55; returns the number of limbs in use */
  int n = 1; const s256 M = ((s256)1 << 56) - 1;
  for (int k = 0; k < nm; k++) {
    s256 v = c[k];
    for (int i = 0; i <= NL; i++) {
      int64_t l = (int64_t)(v & M); if (l >= ((int64_t)1 << 55)) l -= ((int64_t)1 << 56);
      L[i][k] = l; v = (v - l) >> 56; if (l && i + 1 > n) n = i + 1;
    }
  }
  return n;
}
static void prod(s256 *out, const s256 *A, const s256 *B, int D, int S) {
  static _Thread_local int64_t LA[NL + 1][NMX], LB[NL + 1][NMX]; int nm = NMON[D], na = limbs(LA, A, nm), nb = limbs(LB, B, nm); const int *ps = PSTD[D]; const short *pa = PA[D], *pb = PB[D];
  for (int u = 0; u < nm; u++) {
    i128 acc[2 * NL + 1]; for (int k = 0; k <= na + nb - 2; k++) acc[k] = 0;
    for (int i = 0; i < na; i++) for (int j = 0; j < nb; j++) { const int64_t *x = LA[i], *y = LB[j]; i128 s = 0; for (int p = ps[u]; p < ps[u + 1]; p++) s += (i128)x[pa[p]] * y[pb[p]]; acc[i + j] += s; }
    s512 t = 0; for (int k = na + nb - 2; k >= 0; k--) t = (t << 56) + (s512)acc[k];
    out[u] = (s256)(t >> S);
  }
}
static void ldeg(u256 *L, u256 *T, const s256 *c, int D) {
  for (int d = 0; d <= D + 1; d++) L[d] = 0;
  for (int k = 0; k < NMON[D]; k++) L[MDEG[k]] += absi(c[k]);
  T[D + 1] = 0; for (int m = D; m >= 0; m--) T[m] = T[m + 1] + L[m];
}
static u1024 hib(const u256 *Lx, const u256 *Ty, int D) { u1024 s = 0; for (int i = 0; i < D; i++) s += (u1024)Lx[i + 1] * (u1024)Ty[D - i]; return s; }
int tmg_cmul(int D, int wb, int S, int witherr, const unsigned char *in, unsigned char *out) {
  if (!inited) init();
  if (D < 1 || D > DMX || wb < 33 || wb > 256 || S < 8 || S > 192) return 2;
  int nin = D * WT[D][1] + 1, nm = NMON[D]; long nb = (long)wb * nin;
  s256 a[NMX], b[NMX], c[NMX], d[NMX], s[NMX], k1[NMX], k2[NMX], k3[NMX], re[NMX], im[NMX];
  if (unpack(a, in, D, wb) || unpack(b, in + nb, D, wb) || unpack(c, in + 2 * nb, D, wb) || unpack(d, in + 3 * nb, D, wb)) return 1;
  u1024 er = 0, ei = 0;
  if (witherr) {
    u1024 e[4]; for (int i = 0; i < 4; i++) { e[i] = 0; memcpy(&e[i], in + 4 * nb + 128 * i, 128); }
    u256 L[4][DMX + 2], T[4][DMX + 2]; ldeg(L[0], T[0], a, D); ldeg(L[1], T[1], b, D); ldeg(L[2], T[2], c, D); ldeg(L[3], T[3], d, D);
    u1024 na = T[0][0], nb_ = T[1][0], nc = T[2][0], nd = T[3][0], one = 1, r = (one << S) - 1;
    er = na * e[2] + nc * e[0] + nb_ * e[3] + nd * e[1] + e[0] * e[2] + e[1] * e[3] + hib(L[0], T[2], D) + hib(L[1], T[3], D);
    ei = na * e[3] + nd * e[0] + nb_ * e[2] + nc * e[1] + e[0] * e[3] + e[1] * e[2] + hib(L[0], T[3], D) + hib(L[1], T[2], D);
    er = ((er + r) >> S) + (u1024)(2 * nm); ei = ((ei + r) >> S) + (u1024)(2 * nm);
  }
  for (int k = 0; k < nm; k++) s[k] = a[k] + b[k];
  prod(k1, c, s, D, S);
  for (int k = 0; k < nm; k++) s[k] = c[k] + d[k];
  prod(k2, b, s, D, S);
  for (int k = 0; k < nm; k++) s[k] = d[k] - c[k];
  prod(k3, a, s, D, S);
  for (int k = 0; k < nm; k++) { re[k] = k1[k] - k2[k]; im[k] = k1[k] + k3[k]; }
  u256 br, bi; if (pack(out, re, D, wb, &br) || pack(out + nb, im, D, wb, &bi)) return 1;
  memcpy(out + 2 * nb, &er, 128); memcpy(out + 2 * nb + 128, &ei, 128); memcpy(out + 2 * nb + 256, &br, 32); memcpy(out + 2 * nb + 288, &bi, 32);
  return 0;
}
int tmg_l1(int D, int wb, const unsigned char *in, unsigned char *out) { /* out: 32 bytes */
  if (!inited) init();
  if (D < 1 || D > DMX || wb < 33 || wb > 256) return 2;
  s256 a[NMX]; if (unpack(a, in, D, wb)) return 1;
  u256 t = 0; for (int k = 0; k < NMON[D]; k++) t += absi(a[k]);
  memcpy(out, &t, 32); return 0;
}
int tmg_half(int D, int wb, int a, int hi, const unsigned char *in, unsigned char *out) { /* out: packed, bd of 32 bytes */
  if (!inited) init();
  if (D < 1 || D > DMX || wb < 33 || wb > 256) return 2;
  int nin = D * WT[D][1] + 1, nm = NMON[D]; long nb = (long)wb * nin; s256 c[NMX], R[NMX], V[NMX]; if (unpack(c, in, D, wb)) return 1;
  for (int k = 0; k < nm; k++) R[k] = 0;
  { int t[3] = {0, 0, 0}; t[a] = D; R[0] = c[MIDX[t[0]][t[1]][t[2]]]; }
  for (int m = D - 1; m >= 0; m--) {
    int lim = NMON[D - m];
    for (int k = 0; k < lim; k++) {
      int t[3] = {MONT[k][0], MONT[k][1], MONT[k][2]}; s256 v = hi ? R[k] : -R[k];
      if (t[a] > 0) { t[a]--; v += R[MIDX[t[0]][t[1]][t[2]]]; V[k] = v >> 1; }
      else { t[a] = m; V[k] = (v >> 1) + c[MIDX[t[0]][t[1]][t[2]]]; }
    }
    for (int k = 0; k < lim; k++) R[k] = V[k];
  }
  u256 bd; if (pack(out, R, D, wb, &bd)) return 1;
  memcpy(out + nb, &bd, 32); return 0;
}
