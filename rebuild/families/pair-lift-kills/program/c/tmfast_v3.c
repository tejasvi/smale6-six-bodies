/*

 */
#include <stdint.h>
#include <string.h>
typedef __int128 i128;
typedef unsigned __int128 u128;
typedef unsigned _BitInt(512) u512;
#define DMX 12
#define NMX 455
static const int WT[13][2] = {{2, 3}, {3, 5}, {9, 13}, {19, 25}, {22, 36}, {41, 57}, {51, 71}, {78, 100}, {92, 118}, {114, 162}, {166, 196}, {221, 255}, {221, 261}};
static int inited, NMON[DMX + 1], MONT[NMX][3], MDEG[NMX], PSTD[DMX + 1][NMX + 1];
static short MIDX[DMX + 1][DMX + 1][DMX + 1], MULT[NMX][NMX], PA[DMX + 1][50000], PB[DMX + 1][50000];
static void init(void) {
  int n = 0;
  for (int d = 0; d <= DMX; d++) {
    for (int i = 0; i <= d; i++)
      for (int j = 0; j <= i; j++) {
        MONT[n][0] = d - i; MONT[n][1] = i - j; MONT[n][2] = j; MDEG[n] = d; MIDX[d - i][i - j][j] = (short)n; n++;
      }
    NMON[d] = n;
  }
  for (int a = 0; a < NMX; a++)
    for (int b = 0; b < NMX; b++) MULT[a][b] = MDEG[a] + MDEG[b] <= DMX ? MIDX[MONT[a][0] + MONT[b][0]][MONT[a][1] + MONT[b][1]][MONT[a][2] + MONT[b][2]] : (short)-1;
  for (int D = 0; D <= 7; D++) { /* pair lists by target for the degrees in use */
    int p = 0;
    for (int u = 0; u < NMON[D]; u++) {
      PSTD[D][u] = p;
      for (int a = 0; a < NMON[D]; a++)
        for (int b = 0; b < NMON[D]; b++)
          if (MULT[a][b] == u) { PA[D][p] = (short)a; PB[D][p] = (short)b; p++; }
    }
    PSTD[D][NMON[D]] = p;
  }
  inited = 1;
}
static u128 absi(i128 v) { return v < 0 ? (u128)(-v) : (u128)v; }
static int bits(u128 v) { return (uint64_t)(v >> 64) ? 128 - __builtin_clzll((uint64_t)(v >> 64)) : (uint64_t)v ? 64 - __builtin_clzll((uint64_t)v) : 0; }
static void split58(const i128 *x, int64_t *H, int64_t *L, int nm) {
  const i128 M58 = ((i128)1 << 58) - 1;
  for (int k = 0; k < nm; k++) {
    int64_t l = (int64_t)(x[k] & M58);
    if (l >= ((int64_t)1 << 57)) l -= ((int64_t)1 << 58);
    H[k] = (int64_t)((x[k] - l) >> 58); L[k] = l;
  }
}
static void tmul_keep(i128 *out, const i128 *A, const i128 *B, int D) {
  int nm = NMON[D], NZ1[NMX], NZ2[NMX], n1 = 0, n2 = 0;
  int64_t H1[NMX], L1[NMX], H2[NMX], L2[NMX];
  i128 LL[NMX], MI[NMX], HH[NMX];
  split58(A, H1, L1, nm); split58(B, H2, L2, nm);
  for (int k = 0; k < nm; k++) { if (H1[k]) NZ1[n1++] = k; if (H2[k]) NZ2[n2++] = k; MI[k] = 0; HH[k] = 0; LL[k] = 0; }
  if (D <= 7) {
    const int *ps = PSTD[D]; const short *pa = PA[D], *pb = PB[D];
    for (int u = 0; u < nm; u++) { i128 s = 0; for (int p = ps[u]; p < ps[u + 1]; p++) s += (i128)L1[pa[p]] * L2[pb[p]]; LL[u] = s; }
  } else
    for (int a = 0; a < nm; a++) { int lim = NMON[D - MDEG[a]]; for (int b = 0; b < lim; b++) LL[MULT[a][b]] += (i128)L1[a] * L2[b]; }
  for (int i = 0; i < n1; i++) { int a = NZ1[i], lim = NMON[D - MDEG[a]]; for (int b = 0; b < lim; b++) MI[MULT[a][b]] += (i128)H1[a] * L2[b]; }
  for (int i = 0; i < n2; i++) { int b = NZ2[i], lim = NMON[D - MDEG[b]]; for (int a = 0; a < lim; a++) MI[MULT[b][a]] += (i128)L1[a] * H2[b]; }
  for (int i = 0; i < n1; i++) for (int j = 0; j < n2; j++) if (MDEG[NZ1[i]] + MDEG[NZ2[j]] <= D) HH[MULT[NZ1[i]][NZ2[j]]] += (i128)H1[NZ1[i]] * H2[NZ2[j]];
  for (int u = 0; u < nm; u++) { /* floor((HH 2^116 + MI 2^58 + LL) / 2^64) */
    i128 q1 = LL[u] >> 64, q2 = MI[u] >> 6; uint64_t r1 = (uint64_t)LL[u], r2 = (uint64_t)(MI[u] & 63);
    u128 low = ((u128)r2 << 58) + (u128)r1;
    out[u] = (i128)(((u128)HH[u] << 52) + (u128)q2 + (u128)q1 + (low >> 64));
  }
}
static unsigned char USED[DMX + 1][4000];
static int empty(const unsigned char *p, int D, int wb, int nin) { /* unused slots hold the offset only */
  if (!USED[D][0]) for (int k = 0; k < NMON[D]; k++) USED[D][MONT[k][0] + WT[D][0] * MONT[k][1] + WT[D][1] * MONT[k][2]] = 1;
  for (int s = 0; s < nin; s++) if (!USED[D][s]) {
    const unsigned char *q = p + (long)wb * s; u128 lo; memcpy(&lo, q, 16); if (lo || q[wb - 1] != 0x80) return 0;
    for (int j = 16; j < wb - 1; j++) if (q[j]) return 0;
  }
  return 1;
}
static int unpack(i128 *c, const unsigned char *p, int D, int wb) {
  if (!empty(p, D, wb, D * WT[D][1] + 1)) return 1;
  for (int k = 0; k < NMON[D]; k++) {
    const unsigned char *q = p + (long)wb * (MONT[k][0] + WT[D][0] * MONT[k][1] + WT[D][1] * MONT[k][2]);
    u128 lo; memcpy(&lo, q, 16); i128 v = (i128)lo; unsigned char f = v < 0 ? 0xFF : 0;
    for (int j = 16; j < wb - 1; j++) if (q[j] != f) return 1;
    if (q[wb - 1] != (v < 0 ? 0x7F : 0x80)) return 1;
    if (bits(absi(v)) > 117) return 1;
    c[k] = v;
  }
  return 0;
}
static int pack(unsigned char *p, const i128 *c, int D, int wb, int nin, u128 *bd) {
  memset(p, 0, (size_t)wb * nin); for (int s = 0; s < nin; s++) p[(long)wb * s + wb - 1] = 0x80;
  *bd = 0;
  for (int k = 0; k < NMON[D]; k++) {
    if (bits(absi(c[k])) > 117) return 1;
    *bd += absi(c[k]);
    unsigned char *q = p + (long)wb * (MONT[k][0] + WT[D][0] * MONT[k][1] + WT[D][1] * MONT[k][2]);
    u128 lo = (u128)c[k]; memcpy(q, &lo, 16);
    if (c[k] < 0) { for (int j = 16; j < wb - 1; j++) q[j] = 0xFF; q[wb - 1] = 0x7F; }
  }
  return bits(*bd) > 117;
}
static void ldeg(u128 *L, u128 *T, const i128 *c, int D) {
  for (int d = 0; d <= D + 1; d++) L[d] = 0;
  for (int k = 0; k < NMON[D]; k++) L[MDEG[k]] += absi(c[k]);
  T[D + 1] = 0; for (int m = D; m >= 0; m--) T[m] = T[m + 1] + L[m];
}
static u512 hib(const u128 *Lx, const u128 *Ty, int D) { u512 s = 0; for (int i = 0; i < D; i++) s += (u512)Lx[i + 1] * (u512)Ty[D - i]; return s; }
int tm_cmul(int D, int wb, int witherr, const unsigned char *in, unsigned char *out) {
  if (!inited) init();
  if (D < 1 || D > DMX || wb < 17) return 2;
  int nin = D * WT[D][1] + 1, nm = NMON[D]; long nb = (long)wb * nin;
  i128 a[NMX], b[NMX], c[NMX], d[NMX], s[NMX], k1[NMX], k2[NMX], k3[NMX], re[NMX], im[NMX];
  if (unpack(a, in, D, wb) || unpack(b, in + nb, D, wb) || unpack(c, in + 2 * nb, D, wb) || unpack(d, in + 3 * nb, D, wb)) return 1;
  u512 er = 0, ei = 0;
  if (witherr) {
    u512 e[4]; for (int i = 0; i < 4; i++) { e[i] = 0; memcpy(&e[i], in + 4 * nb + 64 * i, 64); }
    u128 L[4][DMX + 2], T[4][DMX + 2]; ldeg(L[0], T[0], a, D); ldeg(L[1], T[1], b, D); ldeg(L[2], T[2], c, D); ldeg(L[3], T[3], d, D);
    u512 na = T[0][0], nb_ = T[1][0], nc = T[2][0], nd = T[3][0], one = 1, r = (one << 64) - 1;
    er = na * e[2] + nc * e[0] + nb_ * e[3] + nd * e[1] + e[0] * e[2] + e[1] * e[3] + hib(L[0], T[2], D) + hib(L[1], T[3], D);
    ei = na * e[3] + nd * e[0] + nb_ * e[2] + nc * e[1] + e[0] * e[3] + e[1] * e[2] + hib(L[0], T[3], D) + hib(L[1], T[2], D);
    er = ((er + r) >> 64) + (u512)(2 * nm); ei = ((ei + r) >> 64) + (u512)(2 * nm);
  }
  for (int k = 0; k < nm; k++) s[k] = a[k] + b[k];
  tmul_keep(k1, c, s, D);
  for (int k = 0; k < nm; k++) s[k] = c[k] + d[k];
  tmul_keep(k2, b, s, D);
  for (int k = 0; k < nm; k++) s[k] = d[k] - c[k];
  tmul_keep(k3, a, s, D);
  for (int k = 0; k < nm; k++) { re[k] = k1[k] - k2[k]; im[k] = k1[k] + k3[k]; }
  u128 br, bi;
  if (pack(out, re, D, wb, nin, &br) || pack(out + nb, im, D, wb, nin, &bi)) return 1;
  memcpy(out + 2 * nb, &er, 64); memcpy(out + 2 * nb + 64, &ei, 64); memcpy(out + 2 * nb + 128, &br, 16); memcpy(out + 2 * nb + 144, &bi, 16);
  return 0;
}
int tm_l1(int D, int wb, const unsigned char *in, unsigned char *out) { /* out: 16 bytes */
  if (!inited) init();
  if (D < 1 || D > DMX || wb < 17) return 2;
  i128 a[NMX]; if (unpack(a, in, D, wb)) return 1;
  u128 t = 0; for (int k = 0; k < NMON[D]; k++) t += absi(a[k]);
  memcpy(out, &t, 16); return 0;
}
int tm_half(int D, int wb, int a, int hi, const unsigned char *in, unsigned char *out) { /* u_a -> (u_a +- 1) / 2 by Horner over the layers of u_a, digitwise floor halving; out: packed, bd of 16 bytes */
  if (!inited) init();
  if (D < 1 || D > DMX || wb < 17) return 2;
  int nin = D * WT[D][1] + 1, nm = NMON[D]; long nb = (long)wb * nin; i128 c[NMX], R[NMX], V[NMX]; if (unpack(c, in, D, wb)) return 1;
  for (int k = 0; k < nm; k++) R[k] = 0;
  { int t[3] = {0, 0, 0}; t[a] = D; R[0] = c[MIDX[t[0]][t[1]][t[2]]]; }
  for (int m = D - 1; m >= 0; m--) {
    int lim = NMON[D - m];
    for (int k = 0; k < lim; k++) {
      int t[3] = {MONT[k][0], MONT[k][1], MONT[k][2]}; i128 v = hi ? R[k] : -R[k];
      if (t[a] > 0) { t[a]--; v += R[MIDX[t[0]][t[1]][t[2]]]; V[k] = v >> 1; }
      else { t[a] = m; V[k] = (v >> 1) + c[MIDX[t[0]][t[1]][t[2]]]; }
    }
    for (int k = 0; k < lim; k++) R[k] = V[k];
  }
  u128 bd; if (pack(out, R, D, wb, nin, &bd)) return 1;
  memcpy(out + nb, &bd, 16); return 0;
}
int tm_vec(int D, int wb, const unsigned char *in, double *out) {
  if (!inited) init();
  if (D < 1 || D > DMX || wb < 17) return 2;
  i128 c[NMX]; if (unpack(c, in, D, wb)) return 1;
  for (int k = 0; k < NMON[D]; k++) out[k] = (double)c[k] * 0x1p-64;
  return 0;
}
