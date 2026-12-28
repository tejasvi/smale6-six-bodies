/* mixtm4c_v3.inc: the functions of mixtm4c_v3.c for one degree ND (included once for every degree) */
#define NM ((ND + 1) * (ND + 2) * (ND + 3) / 6)
#define DEG FN(DEG)
#define TG FN(TG)
#define CNT FN(CNT)
#define EX FN(EX)
#define IDX FN(IDX)
#define INIT FN(INIT)
static int DEG[NM], TG[NM][NM], CNT[ND + 2], EX[NM][3], IDX[ND + 1][ND + 1][ND + 1], INIT = 0;
static void FN(init)(void) {
  int n = 0; for (int d = 0; d <= ND; d++) { for (int i = 0; i <= d; i++) for (int j = 0; j <= i; j++) { EX[n][0] = d - i; EX[n][1] = i - j; EX[n][2] = j; DEG[n] = d; IDX[d - i][i - j][j] = n; n++; } CNT[d] = n; }
  for (int a = 0; a < NM; a++) for (int b = 0; b < NM; b++) TG[a][b] = DEG[a] + DEG[b] <= ND ? IDX[EX[a][0] + EX[b][0]][EX[a][1] + EX[b][1]][EX[a][2] + EX[b][2]] : -1;
  INIT = 1;
}
/* floor of the product sums: r[k] = floor(sum_{i+j=k} x_i y_j / 2^64) */
static void FN(conv)(const i128 *x, const i128 *y, i128 *r) {
  u128 LL[NM]; uint64_t CY[NM]; i128 M[NM], HH[NM]; memset(LL, 0, sizeof LL); memset(CY, 0, sizeof CY); memset(M, 0, sizeof M); memset(HH, 0, sizeof HH);
  uint64_t yl[NM]; int64_t yh[NM]; for (int j = 0; j < NM; j++) { yl[j] = (uint64_t)y[j]; yh[j] = (int64_t)(y[j] >> 64); }
  for (int i = 0; i < NM; i++) {
    if (x[i] == 0) continue; uint64_t xl = (uint64_t)x[i]; int64_t xh = (int64_t)(x[i] >> 64); const int *t = TG[i]; int c = CNT[ND - DEG[i]];
    for (int j = 0; j < c; j++) { int k = t[j]; u128 p = (u128)xl * yl[j]; LL[k] += p; CY[k] += LL[k] < p; M[k] += (i128)xh * (i128)(u128)yl[j] + (i128)yh[j] * (i128)(u128)xl; HH[k] += (i128)xh * yh[j]; }
  }
  for (int k = 0; k < NM; k++) r[k] = (i128)(((u128)HH[k] << 64) + (u128)M[k] + (LL[k] >> 64) + ((u128)CY[k] << 64));
}
static void FN(degs)(const i128 *x, u128 *s) { for (int d = 0; d <= ND; d++) s[d] = 0; for (int i = 0; i < NM; i++) s[DEG[i]] += ab(x[i]); }
static big FN(hib)(const u128 *a, const u128 *b) { big r = 0, t = 0; for (int i = 0; i < ND; i++) { t += b[ND - i]; r += (big)a[i + 1] * t; } return r; }
static big FN(suma)(const u128 *a) { big r = 0; for (int i = 0; i <= ND; i++) r += a[i]; return r; }
int FN(cmul)(const i128 *a, const i128 *b, const i128 *c, const i128 *d, const uint8_t *e, i128 *re, i128 *im, uint8_t *o, int ser) {
  if (!INIT) FN(init)(); i128 s[NM], t[NM], k1[NM], k2[NM], k3[NM]; for (int i = 0; i < NM; i++) s[i] = a[i] + b[i]; FN(conv)(c, s, k1); for (int i = 0; i < NM; i++) t[i] = c[i] + d[i]; FN(conv)(b, t, k2); for (int i = 0; i < NM; i++) t[i] = d[i] - c[i]; FN(conv)(a, t, k3);
  big br = 0, bi = 0; for (int i = 0; i < NM; i++) { re[i] = k1[i] - k2[i]; im[i] = k1[i] + k3[i]; br += ab(re[i]); bi += ab(im[i]); }
  big er = 0, ei = 0;
  if (!ser) {
    u128 A[ND + 1], B[ND + 1], C[ND + 1], Q[ND + 1]; FN(degs)(a, A); FN(degs)(b, B); FN(degs)(c, C); FN(degs)(d, Q); big na = FN(suma)(A), nb = FN(suma)(B), nc = FN(suma)(C), nd = FN(suma)(Q), ea = rd(e), eb = rd(e + 32), ec = rd(e + 64), ed = rd(e + 96), up = ((big)1 << 64) - 1;
    er = ((na * ec + nc * ea + nb * ed + nd * eb + ea * ec + eb * ed + FN(hib)(A, C) + FN(hib)(B, Q) + up) >> 64) + 2 * NM; ei = ((na * ed + nd * ea + nb * ec + nc * eb + ea * ed + eb * ec + FN(hib)(A, Q) + FN(hib)(B, C) + up) >> 64) + 2 * NM;
  }
  wr(o, er); wr(o + 32, br); wr(o + 64, ei); wr(o + 96, bi); return 0;
}
void FN(add)(const i128 *a, const i128 *b, i128 *r, int sub) { if (sub) for (int i = 0; i < NM; i++) r[i] = a[i] - b[i]; else for (int i = 0; i < NM; i++) r[i] = a[i] + b[i]; }
void FN(neg)(const i128 *a, i128 *r) { for (int i = 0; i < NM; i++) r[i] = -a[i]; }
void FN(scale)(const i128 *a, const i128 *v, i128 *r) { for (int i = 0; i < NM; i++) r[i] = (i128)((u128)a[i] * (u128)v[0]); }
void FN(n1)(const i128 *a, u128 *o) { u128 s = 0; for (int i = 0; i < NM; i++) s += ab(a[i]); o[0] = s; }
/* presAffT with wn = 1, cn = +-1, k = 1 along axis ax: Horner, floor of every digit */
void FN(split)(const i128 *x, int ax, int cn, i128 *r, u128 *bd) {
  if (!INIT) FN(init)(); i128 R[NM], Q[NM]; memset(R, 0, sizeof R);
  for (int i = 0; i < NM; i++) if (EX[i][ax] == ND) { int e[3] = {EX[i][0], EX[i][1], EX[i][2]}; e[ax] = 0; R[IDX[e[0]][e[1]][e[2]]] = x[i]; }
  for (int n = ND - 1; n >= 0; n--) {
    for (int i = 0; i < NM; i++) Q[i] = cn > 0 ? R[i] : -R[i];
    for (int i = 0; i < NM; i++) if (R[i] != 0 && DEG[i] < ND) { int e[3] = {EX[i][0], EX[i][1], EX[i][2]}; e[ax]++; Q[IDX[e[0]][e[1]][e[2]]] += R[i]; }
    for (int i = 0; i < NM; i++) R[i] = Q[i] >> 1;
    for (int i = 0; i < NM; i++) if (EX[i][ax] == n) { int e[3] = {EX[i][0], EX[i][1], EX[i][2]}; e[ax] = 0; R[IDX[e[0]][e[1]][e[2]]] += x[i]; }
  }
  u128 s = 0; for (int i = 0; i < NM; i++) { r[i] = R[i]; s += ab(R[i]); } bd[0] = s;
}
void FN(keep)(const i128 *x, int dg, int nocst, i128 *r) { if (!INIT) FN(init)(); for (int i = 0; i < NM; i++) r[i] = (DEG[i] <= dg && !(nocst && i == 0)) ? x[i] : 0; }
#undef NM
#undef DEG
#undef TG
#undef CNT
#undef EX
#undef IDX
#undef INIT
