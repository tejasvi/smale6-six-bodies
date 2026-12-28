/* one of the programs behind write_sides.py; compiled by make.sh */
#include <math.h>
#include <string.h>
#include <stdlib.h>
#define MX 286
static int D = -1, NM, NP[9], *PI_[1], e3[MX][3], dg[MX], idx[13][13][13]; static int np, (*pr)[3]; static const double R64 = 5.421010862427522e-20;
typedef struct { double r[MX], i[MX], e; } TM;
static double hyp(double a, double b) { a = fabs(a); b = fabs(b); double x = a > b ? a : b, y = a > b ? b : a; return x > 0 ? x + y * y / (2 * x) : 0; }
static void init(int d) {
    if (d == D) return; D = d; NM = 0; for (int t = 0; t <= d; t++) for (int i = 0; i <= t; i++) for (int j = 0; j <= i; j++) { e3[NM][0] = t - i; e3[NM][1] = i - j; e3[NM][2] = j; dg[NM] = t; idx[t - i][i - j][j] = NM; NM++; }
    np = 0; if (pr) free(pr); pr = malloc(sizeof(int) * 3 * 200000); for (int a = 0; a < NM; a++) for (int b = 0; b < NM; b++) if (dg[a] + dg[b] <= d) { pr[np][0] = a; pr[np][1] = b; pr[np][2] = idx[e3[a][0] + e3[b][0]][e3[a][1] + e3[b][1]][e3[a][2] + e3[b][2]]; np++; }
}
static void degs(const double *c, double *n) { for (int d = 0; d <= D; d++) n[d] = 0; for (int t = 0; t < NM; t++) n[dg[t]] += fabs(c[t]); }
static double tot(const double *n) { double s = 0; for (int d = 0; d <= D; d++) s += n[d]; return s; }
static double hib(const double *x, const double *y) { double s = 0, tl = 0; for (int i = 0; i < D; i++) { tl += y[D - i]; s += x[i + 1] * tl; } return s; }
static double sab(const double *c, int t0) { double s = 0; for (int t = t0; t < NM; t++) s += fabs(c[t]); return s; }
static double cm(const TM *a) { return hyp(sab(a->r, 0), sab(a->i, 0)); }
static double magT(const TM *a) { return cm(a) + a->e; }
static void mulT(TM *z, const TM *x, const TM *y, int ser) {
    double rr[MX], ri[MX]; memset(rr, 0, sizeof(double) * NM); memset(ri, 0, sizeof(double) * NM);
    for (int k = 0; k < np; k++) { int a = pr[k][0], b = pr[k][1], c = pr[k][2]; rr[c] += x->r[a] * y->r[b] - x->i[a] * y->i[b]; ri[c] += x->r[a] * y->i[b] + x->i[a] * y->r[b]; }
    double e = 0;
    if (!ser) { double a[13], b[13], c[13], d[13]; degs(x->r, a); degs(x->i, b); degs(y->r, c); degs(y->i, d); double mx = hyp(tot(a), tot(b)), my = hyp(tot(c), tot(d)); e = x->e * my + y->e * mx + x->e * y->e + hyp(hib(a, c) + hib(b, d) + 2 * NM * R64, hib(a, d) + hib(b, c) + 2 * NM * R64) + 2 * R64; }
    memcpy(z->r, rr, sizeof(double) * NM); memcpy(z->i, ri, sizeof(double) * NM); z->e = e;
}
static double low(const TM *a) { double h = hypot(a->r[0], a->i[0]), s = a->e + hyp(sab(a->r, 1), sab(a->i, 1)); return h > s ? h - s : 0; }
static int invT(TM *z, const TM *d, int KN, double *eps) {
    double a = d->r[0], b = d->i[0], n = a * a + b * b; if (n == 0) { *eps = 9; return 0; }
    static __thread TM Z, R, Q; memset(&Z, 0, sizeof Z); Z.r[0] = a / n; Z.i[0] = -b / n;
    for (int k = 0; k < KN; k++) { mulT(&R, &Z, d, 1); for (int t = 0; t < NM; t++) { R.r[t] = -R.r[t]; R.i[t] = -R.i[t]; } R.r[0] += 1; mulT(&Q, &Z, &R, 1); for (int t = 0; t < NM; t++) { Z.r[t] += Q.r[t]; Z.i[t] += Q.i[t]; } }
    Z.e = 0; mulT(&R, &Z, d, 0); for (int t = 0; t < NM; t++) { R.r[t] = -R.r[t]; R.i[t] = -R.i[t]; } R.r[0] += 1; double e = magT(&R); *eps = e; if (e >= 0.999) return 0;
    double m = cm(&Z) * e / (1 - e) * 1.000001 + 2 * R64; *z = Z; z->e = m; return 1;
}

typedef struct { int n; const int *op, *a, *b; const double *kr, *ki; int rm, ro[24], nw, w[16]; } PG;
static double rootup(double q) { double k = ceil(cbrt(q) * 65536 * (1 + 1e-9)); return k / 65536; }
static int fin(const double *N, double mL, double AL, double YL, double HL, double tH, int mode, double *room) {

    double Bn = N[0], u = N[1], iu = N[2], C = N[3], a2 = N[4], be = N[5], x3 = N[6], mm = N[7], M2 = N[8], PY = N[9], Y1 = N[10], Yq = N[11], H = N[12], iw = N[13], iM = N[14], A2 = N[15], A3 = N[16]; double th = rootup(tH), W = 1 + th * th, q = 1 - pow(th, 4), m28 = mL * AL;
    double Md = u + a2 * a2 * a2 + C * be * be * be, Mx = u + a2 + C * be, X1 = tH * (2 * pow(th, 4) + 3 * th * th + 1) + (pow(th, 4) + 3 * th * th + 2); *room = -9; if (!(tH > 0 && th < 1 && tH * Bn <= q * q * m28)) return 0;
    double L3 = q * q * (q * q * m28 - tH * Bn) - tH * 4 * W * W * Md * X1, K2 = 12 * mm * pow(W, 5) * Md * (pow(th, 5) + 1), Kb = (pow(th, 4) + 1) * (W * W * W * mm * Y1 + tH * Yq) * x3 * iu * H * iw * iw / q; double K10 = 12 * pow(W, 4) * (tH * W * Mx * M2 * PY + (a2 * A2 + C * be * A3) * (tH * th * th + 1)), K00 = 12 * pow(W, 4) * tH * Yq * Mx; *room = -8; if (L3 <= 0) return 0;
    double lo = -300, hi = 300; for (int k = 0; k < 60; k++) { double m = (lo + hi) / 2, r = pow(2, m); if (K2 / r + (Kb * K10 / (r * r) + Kb * K00 / (r * r * r)) * iM < L3) hi = m; else lo = m; } double r = pow(2, hi) * 1.02;
    if (mode == 0) { double rT = 1e4 * (1 + mL) / W; *room = log10(rT / r); return r * 1.05 <= rT; }
    double KbL = q * (q * q * mL * YL - tH * Yq) * HL / (be * be * u * pow((tH + 1) * (1 + a2 * a2 * a2), 2) * W * W); *room = -6; if (KbL <= 0) return 0; double v = M2 * r * r * r * (W * th * th * th * r + mm * W * W * W) / (KbL * KbL * KbL); *room = -log10(v) / 3; return v < 0.95;
}
static __thread TM *RG = 0; static __thread double DBG[24];

static int runp(const PG *p, int i0, int i1, int KN) {
    for (int k = i0; k < i1; k++) { TM *z = RG + 9 + k, *x = RG + p->a[k], *y = RG + p->b[k];
        switch (p->op[k]) {
            case 0: for (int t = 0; t < NM; t++) { z->r[t] = x->r[t] + y->r[t]; z->i[t] = x->i[t] + y->i[t]; } z->e = x->e + y->e; break;
            case 1: for (int t = 0; t < NM; t++) { z->r[t] = x->r[t] - y->r[t]; z->i[t] = x->i[t] - y->i[t]; } z->e = x->e + y->e; break;
            case 2: mulT(z, x, y, 0); break;
            case 3: for (int t = 0; t < NM; t++) { z->r[t] = -x->r[t]; z->i[t] = -x->i[t]; } z->e = x->e; break;
            case 4: { double c = p->kr[k]; for (int t = 0; t < NM; t++) { z->r[t] = c * x->r[t]; z->i[t] = c * x->i[t]; } z->e = fabs(c) * x->e; break; }
            case 5: memset(z, 0, sizeof *z); z->r[0] = p->kr[k]; z->i[0] = p->ki[k]; z->e = 2 * R64; break;
            case 6: { double e; if (!invT(z, x, KN, &e)) return k; break; } } }
    return -1;
}
typedef struct { double c[6][2][MX]; double rad[6]; double bx[3][2]; } PT;
static int DP, NMP, ep[MX][3], ixp[13][13][13]; static double BN[13][13];
static void initP(int d) { DP = d; NMP = 0; for (int t = 0; t <= d; t++) for (int i = 0; i <= t; i++) for (int j = 0; j <= i; j++) { ep[NMP][0] = t - i; ep[NMP][1] = i - j; ep[NMP][2] = j; ixp[t - i][i - j][j] = NMP; NMP++; } for (int n = 0; n < 13; n++) for (int k = 0; k <= n; k++) BN[n][k] = (k == 0 || k == n) ? 1 : BN[n - 1][k - 1] + BN[n - 1][k]; }
static void half(PT *o, const PT *p, int ax, int sg) {
    *o = *p; memset(o->c, 0, sizeof o->c); for (int l = 0; l < 6; l++) for (int q = 0; q < 2; q++) for (int t = 0; t < NMP; t++) { double v = p->c[l][q][t]; if (v == 0) continue; int n = ep[t][ax]; double h = ldexp(v, -n); for (int b = 0; b <= n; b++) { int e[3] = {ep[t][0], ep[t][1], ep[t][2]}; e[ax] = b; o->c[l][q][ixp[e[0]][e[1]][e[2]]] += (sg > 0 || (n - b) % 2 == 0) ? h * BN[n][b] : -h * BN[n][b]; } }
    for (int l = 0; l < 6; l++) o->rad[l] += 2 * NMP * R64; o->bx[ax][1] = p->bx[ax][1] / 2; o->bx[ax][0] = p->bx[ax][0] + sg * o->bx[ax][1];
}
static void loadM(const PT *p) {
    for (int i = 0; i < 3; i++) { TM *z = RG + i; memset(z, 0, sizeof *z); z->r[0] = p->bx[i][0]; int e[3] = {0, 0, 0}; e[i] = 1; z->r[idx[e[0]][e[1]][e[2]]] = p->bx[i][1]; }
    for (int l = 0; l < 6; l++) { TM *z = RG + 3 + l; memset(z, 0, sizeof *z); double xr = 0, xi = 0; for (int t = 0; t < NMP; t++) { int d = ep[t][0] + ep[t][1] + ep[t][2]; if (d <= D) { int k = idx[ep[t][0]][ep[t][1]][ep[t][2]]; z->r[k] = p->c[l][0][t]; z->i[k] = p->c[l][1][t]; } else { xr += fabs(p->c[l][0][t]); xi += fabs(p->c[l][1][t]); } } z->e = p->rad[l] + hyp(xr, xi); }
}
static int axisof(const TM *a, const PT *p) { double v[3] = {0, 0, 0}; for (int t = 1; t < NM; t++) for (int k = 0; k < 3; k++) v[k] += e3[t][k] * dg[t] * (fabs(a->r[t]) + fabs(a->i[t])); return v[0] >= v[1] && v[0] >= v[2] ? 0 : v[1] >= v[2] ? 1 : 2; }

static int axisw(const PG *p, int lim) { double v[3] = {0, 0, 0}; for (int j = 0; j < p->nw; j++) { if (p->w[j] >= lim) continue; const TM *a = RG + p->w[j]; double h = hypot(a->r[0], a->i[0]) + 1e-300, u[3] = {0, 0, 0}; for (int t = 1; t < NM; t++) for (int k = 0; k < 3; k++) if (e3[t][k]) u[k] += fabs(a->r[t]) + fabs(a->i[t]); for (int k = 0; k < 3; k++) if (u[k] / h > v[k]) v[k] = u[k] / h; } return v[0] >= v[1] && v[0] >= v[2] ? 0 : v[1] >= v[2] ? 1 : 2; }
typedef struct { int kn, maxd, maxn, mode; int nodes, nS, nE[4], nopen, len; int *tree; int cap; double lost; int why[4096]; double minroom; int opn[8]; } ST;

static int rec(const PT *p, const PG *pg, int nv, int d, ST *s) {
    if (s->len + 2 > s->cap || s->nodes >= s->maxn) { s->lost += pow(.5, d); s->nopen++; if (s->len < s->cap) s->tree[s->len++] = 99; return 0; }
    s->nodes++; int ax = -1;
    for (int v = 0; v < nv; v++) { const PG *P = pg + v; loadM(p); int f = runp(P, 0, P->rm - 9 + 1, s->kn); int ia;
        if (f < 0) { const TM *m = RG + P->rm; double a = m->r[0], b = m->i[0], lr, li, h = hypot(a, b); if (a <= 0) { lr = -a / h; li = b / h; } else { lr = 0; li = b >= 0 ? 1 : -1; }
            double r0 = -(lr * a - li * b), rs = m->e; for (int t = 1; t < NM; t++) rs += fabs(lr * m->r[t] - li * m->i[t]); if (rs * 1.001 < r0) { s->nS++; s->tree[s->len++] = 10; return 1; } }
        if (f < 0) f = runp(P, P->rm - 9 + 1, P->n, s->kn);
        if (f >= 0) { if (v < 4) s->why[(P->a[f]) % 4096]++; ia = axisw(P, 9 + f); if (ax < 0) ax = ia; continue; }
        double N[17]; for (int k = 0; k < 17; k++) N[k] = magT(RG + P->ro[3 + k]) * 1.0001; double tH = magT(RG + P->ro[20]) * 1.0001, mL = low(RG + P->rm), AL = low(RG + P->ro[0]), YL = low(RG + P->ro[1]), HL = low(RG + P->ro[2]), room;
        int ok = fin(N, mL, AL, YL, HL, tH, s->mode, &room); for (int k = 0; k < 17; k++) DBG[k] = N[k]; DBG[17] = mL; DBG[18] = AL; DBG[19] = YL; DBG[20] = HL; DBG[21] = tH; DBG[22] = room;
        if (ok) { s->nE[v]++; if (room < s->minroom) s->minroom = room; s->tree[s->len++] = 20 + v; return 1; }
        ia = axisw(P, 9 + P->n); if (ax < 0) ax = ia; s->opn[room < -7.5 ? 0 : room < -5 ? 1 : 2]++; }
    if (d >= s->maxd) { s->nopen++; s->lost += pow(.5, d); s->tree[s->len++] = 99; return 0; }
    if (ax < 0) ax = 0; s->tree[s->len++] = ax; int r = 1; for (int g = -1; g <= 1; g += 2) { PT q; half(&q, p, ax, g); r &= rec(&q, pg, nv, d + 1, s); } return r;
}

int dpk_tree(int deg, int dp, const double *cf, const double *rad, const double *box, int nv, const int *n, const int *off, const int *op, const int *a, const int *b, const double *kr, const double *ki, const int *rm, const int *ro, const int *nw, const int *wt, int kn, int maxd, int maxn, int mode, int *tree, int cap, int *info, double *dinfo) {
    init(deg); initP(dp); if (!RG) RG = malloc(sizeof(TM) * 1200); PT p; memset(&p, 0, sizeof p); for (int l = 0; l < 6; l++) for (int q = 0; q < 2; q++) { for (int t = 0; t < NMP; t++) p.c[l][q][t] = cf[(l * 2 + q) * NMP + t]; } for (int l = 0; l < 6; l++) p.rad[l] = hyp(rad[l], rad[6 + l]); for (int i = 0; i < 3; i++) { p.bx[i][0] = box[2 * i]; p.bx[i][1] = box[2 * i + 1]; }
    PG pg[4]; for (int v = 0; v < nv; v++) { int o = off[v]; pg[v].n = n[v]; pg[v].op = op + o; pg[v].a = a + o; pg[v].b = b + o; pg[v].kr = kr + o; pg[v].ki = ki + o; pg[v].rm = rm[v]; for (int k = 0; k < 22; k++) pg[v].ro[k] = ro[22 * v + k]; pg[v].nw = nw[v]; for (int k = 0; k < nw[v]; k++) pg[v].w[k] = wt[16 * v + k]; }
    static __thread ST s; memset(&s, 0, sizeof s); s.kn = kn; s.maxd = maxd; s.maxn = maxn; s.mode = mode; s.tree = tree; s.cap = cap; s.minroom = 99; int ok = rec(&p, pg, nv, 0, &s);
    info[0] = s.nodes; info[1] = s.nS; info[2] = s.nE[0] + s.nE[1] + s.nE[2] + s.nE[3]; info[3] = s.nopen; info[4] = s.len; for (int k = 0; k < 4; k++) info[5 + k] = s.nE[k]; int bw = 0; for (int k = 0; k < 4096; k++) if (s.why[k] > s.why[bw]) bw = k; info[9] = s.why[bw] ? bw : -1; info[10] = s.why[bw]; for (int k = 0; k < 3; k++) info[11 + k] = s.opn[k]; dinfo[0] = s.lost; dinfo[1] = s.minroom; for (int k = 0; k < 23; k++) dinfo[2 + k] = DBG[k]; return ok;
}
