/* The product of two complex polynomials of total degree 6 in three variables, cut off at degree 6, with the sums of what is kept and of what is dropped.
   The polynomials come as whole numbers with one slot of w bytes for a coefficient, as cm_mul in ptm_ref_v1.py reads them; the result is the same, only quicker.
   product returns 0 when a coefficient has more than 62 bits: then the long way is taken. */
#include <stdint.h>
#include <string.h>

typedef __int128 i128;
typedef unsigned __int128 u128;
enum { M = 84, S = 1015, F = 2197 };
static int K[M], keep[F], ready;

static void setup(void)
{
    int n = 0;
    for (int c = 0; c <= 6; c++)
        for (int b = 0; b + c <= 6; b++)
            for (int a = 0; a + b + c <= 6; a++) {
                K[n] = a + 13 * b + 169 * c;
                keep[K[n++]] = 1;
            }
    ready = 1;
}

/* the signed coefficient of a slot; the slot below lends one when its value is negative */
static int digits(const uint8_t *p, int w, int64_t *c)
{
    for (int i = 0; i < M; i++) {
        const uint8_t *q = p + (long)K[i] * w;
        uint64_t v;
        memcpy(&v, q, 8);
        uint64_t one = K[i] ? q[-1] >> 7 : 0, u = v + one;
        int full = one && u == 0;
        int64_t s = (int64_t)u;
        uint8_t want = full ? 0xff : s < 0 ? 0xff : 0;
        for (int k = 8; k < w; k++)
            if (q[k] != want)
                return 0;
        if (s >= (int64_t)1 << 62 || s <= -((int64_t)1 << 62))
            return 0;
        c[i] = s;
    }
    return 1;
}

static void put(uint8_t *p, int w, const i128 *d)
{
    int lend = 0;
    for (int j = 0; j < S; j++, p += w) {
        i128 v = d[j] - lend;
        memcpy(p, &v, 16);
        lend = v < 0;
        memset(p + 16, lend ? 0xff : 0, w - 16);
    }
    *p = lend ? 0xff : 0;
}

/* a, b: real and imaginary part, S slots and one byte more; r, i: the kept part divided by 2^60, rounded down; sums: kept and dropped, real then imaginary, 24 bytes each */
int product(int w, const uint8_t *ar, const uint8_t *ai, const uint8_t *br, const uint8_t *bi, uint8_t *r, uint8_t *i, uint8_t *sums)
{
    int64_t x[M], y[M], u[M], v[M];
    static __thread u128 lo[2][F];
    static __thread i128 hi[2][F], d[S];
    if (!ready)
        setup();
    if (w < 17 || !digits(ar, w, x) || !digits(ai, w, y) || !digits(br, w, u) || !digits(bi, w, v))
        return 0;
    memset(lo, 0, sizeof lo);
    memset(hi, 0, sizeof hi);
    for (int m = 0; m < M; m++) {
        if (!x[m] && !y[m])
            continue;
        for (int n = 0; n < M; n++) {
            int k = K[m] + K[n];
            i128 p = (i128)x[m] * u[n] - (i128)y[m] * v[n], q = (i128)x[m] * v[n] + (i128)y[m] * u[n];
            lo[0][k] += (uint64_t)p;
            hi[0][k] += p >> 64;
            lo[1][k] += (uint64_t)q;
            hi[1][k] += q >> 64;
        }
    }
    for (int t = 0; t < 2; t++) {
        u128 s[2][3] = {{0}};
        memset(d, 0, sizeof d);
        for (int k = 0; k < F; k++) {
            i128 h = hi[t][k] + (i128)(lo[t][k] >> 64);
            uint64_t z[3] = {(uint64_t)lo[t][k], (uint64_t)h, (uint64_t)(h >> 64)};
            if (keep[k])
                d[k] = (i128)(((u128)((z[1] >> 60) | (z[2] << 4)) << 64) | (u128)((z[0] >> 60) | (z[1] << 4)));
            if ((int64_t)z[2] < 0) {
                u128 c = 1;
                for (int j = 0; j < 3; j++) {
                    c += (uint64_t)~z[j];
                    z[j] = (uint64_t)c;
                    c >>= 64;
                }
            }
            for (int j = 0; j < 3; j++)
                s[!keep[k]][j] += z[j];
        }
        for (int j = 0; j < 2; j++) {
            s[j][1] += s[j][0] >> 64;
            s[j][2] += s[j][1] >> 64;
            for (int n = 0; n < 3; n++) {
                uint64_t o = (uint64_t)s[j][n];
                memcpy(sums + 48 * t + 24 * j + 8 * n, &o, 8);
            }
        }
        put(t ? i : r, w, d);
    }
    return 1;
}
