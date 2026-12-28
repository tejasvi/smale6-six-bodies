/* Krawczyk's test with a sharper residual: the values of the equations at the centres are taken once more with all coefficients up to degree 10
   (the centres themselves have degree 6), so that less is cut off; the derivatives stay in degree 6. The rules of rounding are those of exact.c. */
#include "exact.c"
enum { HK = 286, HA = 1771, HMARGIN = 2 * HK };             /* monomials of degree <= 10 and <= 20 in three variables */
typedef struct { i128 c[2 * HK], L, e; } big;
static short hplace[HK][HK];

static void hplaces(void) {
    static short num[21][21][21], mono[HK][3];
    int m = 0;
    for (int d = 0; d <= 20; d++)
        for (int a = d; a >= 0; a--)
            for (int b = d - a; b >= 0; b--, m++) {
                num[a][b][d - a - b] = m;
                if (m < HK) { mono[m][0] = a; mono[m][1] = b; mono[m][2] = d - a - b; }
            }
    for (int i = 0; i < HK; i++)
        for (int j = 0; j < HK; j++) hplace[i][j] = num[mono[i][0] + mono[j][0]][mono[i][1] + mono[j][1]][mono[i][2] + mono[j][2]];
}

static void widen(big *r, const model *a) {
    memset(r, 0, sizeof *r);
    memcpy(r->c, a->c, NK * sizeof(i128));
    memcpy(r->c + HK, a->c + NK, NK * sizeof(i128));
    r->L = a->L;
    r->e = a->e;
}

static int hmul(big *r, const big *a, const big *b) {
    static wide s[2][HA];
    wide kept = { 0, 0 }, cut = { 0, 0 };
    memset(s, 0, sizeof s);
    for (int i = 0; i < HK; i++) {
        i128 ar = a->c[i], ai = a->c[HK + i];
        if (!ar && !ai) continue;
        for (int j = 0; j < HK; j++) {
            i128 br = b->c[j], bi = b->c[HK + j];
            if (!br && !bi) continue;
            wide *re = s[0] + hplace[i][j], *im = s[1] + hplace[i][j];
            addmul(re, ar, br); addmul(re, -ai, bi); addmul(im, ar, bi); addmul(im, ai, br);
        }
    }
    int ok = guard(a->L, b->L);
    addmul(&cut, a->e, b->L + b->e);
    addmul(&cut, b->e, a->L);
    for (int p = 0; p < 2; p++) {
        for (int k = 0; k < HK; k++) { plus(&kept, size(s[p][k])); r->c[p * HK + k] = down(s[p][k]); }
        for (int k = HK; k < HA; k++) plus(&cut, size(s[p][k]));
    }
    r->L = up(kept) + HMARGIN;
    r->e = up(cut) + HMARGIN;
    return ok;
}

static void hadd(big *r, const big *a, const big *b, int sign) {
    for (int k = 0; k < 2 * HK; k++) r->c[k] = a->c[k] + sign * b->c[k];
    r->L = a->L + b->L;
    r->e = a->e + b->e;
}

static i128 hbound(const big *a) {
    i128 s = a->e;
    for (int k = 0; k < 2 * HK; k++) s += a->c[k] < 0 ? -a->c[k] : a->c[k];
    return s;
}

/* bounds rho for the n sums Y[i][j] F[j](centres) with F in degree 10; 0 if a guard fails. form 1: a bound of each sum of products;
   form 2 and 3: the sum of the products of a bound of Y[i][j] and a bound of F[j]. The F[j] are kept for the next call with the same centres. */
static int residual(int form, int n, int m, const int *p, const int *fo, const i128 *cst, const model *cen, const model *Y, const model *par, int pars, i128 *rho) {
    static int ready, kept_ok;
    static const int *kept;
    static model at[8 + 8];
    static big F[8], acc, t, y;
    if (!ready) hplaces();
    int ok = kept == p && !memcmp(at, cen, n * sizeof *at) && !memcmp(at + 8, par, pars * sizeof *at);
    ready = 1;
    if (!ok) {
        big *v = malloc((size_t)(m + n + pars) * sizeof *v), *c = v + m, *q = c + n;
        kept = p;
        kept_ok = 1;
        for (int i = 0; i < n; i++) widen(c + i, cen + i);
        for (int i = 0; i < pars; i++) widen(q + i, par + i);
        for (int i = 0; i < m; i++, p += 3) {
            const big *a = v + i - p[1], *b = v + i - p[2];
            switch (p[0]) {
            case 0: v[i] = c[p[1]]; break;
            case 1: v[i] = q[p[1]]; break;
            case 2: memset(v + i, 0, sizeof *v); v[i].c[0] = cst[2 * p[1]]; v[i].c[HK] = cst[2 * p[1] + 1]; v[i].L = hbound(v + i); break;
            case 3: hadd(v + i, a, b, 1); break;
            case 4: hadd(v + i, a, b, -1); break;
            case 5: for (int k = 0; k < 2 * HK; k++) v[i].c[k] = -a->c[k]; v[i].L = a->L; v[i].e = a->e; break;
            default: kept_ok &= hmul(v + i, a, b);
            }
        }
        for (int j = 0; j < n; j++) F[j] = v[fo[j]];
        memcpy(at, cen, n * sizeof *at);
        memcpy(at + 8, par, pars * sizeof *at);
        free(v);
    }
    ok = kept_ok;
    for (int i = 0; i < n && form != 1; i++) {
        wide s = { 0, 0 };
        for (int j = 0; j < n; j++) addmul(&s, bound(Y + i * n + j), hbound(F + j));
        rho[i] = down(s) + 1;
    }
    for (int i = 0; i < n && form == 1; i++) {
        memset(&acc, 0, sizeof acc);
        for (int j = 0; j < n; j++) { widen(&y, Y + i * n + j); ok &= hmul(&t, &y, F + j); hadd(&acc, &acc, &t, 1); }
        rho[i] = hbound(&acc) + 1;
    }
    return ok;
}

/* as radii in exact.c, with the residual above, bounded with the inverse Yr; pars = number of the parameters */
int sharp_radii(int form, int n, int m, const int *fp, const int *fo, int mj, const int *jp, const int *jo, const i128 *cst, const model *cen, const model *Y,
                const model *Yr, const model *par, int pars, int most, i128 *rad)
{
    static int ready;
    if (!ready) { places(); ready = 1; }
    model *v = malloc((size_t)mj * sizeof *v), *wideset = malloc((size_t)n * sizeof *v), acc, t;
    i128 rho[8], B[8][8];
    int good = residual(form, n, m, fp, fo, cst, cen, Yr, par, pars, rho), pass = 0;
    for (int i = 0; i < n; i++) rad[i] = (i128)1 << 20;
    for (int round = 0; round < most && !pass; round++) {
        for (int i = 0; i < n; i++) { wideset[i] = cen[i]; wideset[i].e += rad[i]; }
        run(mj, jp, cst, wideset, par, v);
        pass = good;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++) {
                memset(&acc, 0, sizeof acc);
                if (i == j) { acc.c[0] = (i128)1 << SC; acc.L = acc.c[0]; }
                for (int k = 0; k < n; k++) { mul(&t, Y + i * n + k, v + jo[k * n + j]); add(&acc, &acc, &t, -1); }
                B[i][j] = bound(&acc);
            }
        i128 next[8];
        for (int i = 0; i < n; i++) {
            wide s = { 0, 0 }, all = shifted(rho[i]);
            for (int j = 0; j < n; j++) addmul(&s, B[i][j], rad[j]);
            next[i] = (rho[i] + down(s)) * 27 / 20 + 1;
            plus(&all, s);
            pass &= less(all, shifted(rad[i]));
        }
        if (pass) break;
        for (int i = 0; i < n; i++) { rad[i] = next[i]; if (next[i] > (i128)64 << SC) round = most; }
    }
    free(v);
    free(wideset);
    return pass;
}

/* product of two models, for the reciprocals */
int product(const model *a, const model *b, model *r) {
    static int ready;
    if (!ready) { places(); ready = 1; }
    return mul(r, a, b);
}
