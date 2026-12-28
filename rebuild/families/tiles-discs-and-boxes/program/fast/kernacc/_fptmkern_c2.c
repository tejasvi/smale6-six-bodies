#define PY_SSIZE_T_CLEAN 
#include <Python.h>
#include "cpython/longintrepr.h"
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
typedef __int128 i128;
typedef unsigned __int128 u128;
#define MAXS 960
#define SW (MAXS / 64 + 2)
#define NWD (SW + 4)
#define NACC (SW + 8)
static void *grow(void **p, size_t *cap, size_t need)
{
    if (need > *cap) {
        void *q = realloc(*p, need);
        if (!q)
            return NULL;
        *p = q;
        *cap = need;
    }
    return *p;
}
static unsigned char *BUF[4];
static size_t BUFCAP[4];
static uint64_t *MAG[4];
static size_t MAGCAP[4];
static signed char *SG[4];
static size_t SGCAP[4];
static unsigned char *OUTB;
static size_t OUTCAP;
static inline uint64_t rd64(const unsigned char *b, size_t len, size_t off, int nbits, unsigned char ext)
{
    size_t by = off >> 3;
    int sh = (int)(off & 7);
    u128 x = 0;
    for (int k = 0; k < 9; k++) {
        size_t i = by + k;
        unsigned char c = i < len ? b[i] : ext;
        x |= (u128)c << (8 * k);
    }
    uint64_t v = (uint64_t)(x >> sh);
    return nbits >= 64 ? v : (v & ((((uint64_t)1) << nbits) - 1));
}
static Py_ssize_t get_bytes(PyObject *v, int w, Py_ssize_t minbytes, unsigned char *ext)
{
    if (!PyLong_Check(v)) {
        PyErr_SetString(PyExc_TypeError, "fptmflint: int expected");
        return -1;
    }
    Py_ssize_t need = PyLong_AsNativeBytes(v, NULL, 0, Py_ASNATIVEBYTES_LITTLE_ENDIAN);
    if (need < 0)
        return -1;
    Py_ssize_t n = need + 16;
    if (n < minbytes)
        n = minbytes;
    if (!grow((void **)&BUF[w], &BUFCAP[w], (size_t)n)) {
        PyErr_NoMemory();
        return -1;
    }
    Py_ssize_t r = PyLong_AsNativeBytes(v, BUF[w], n, Py_ASNATIVEBYTES_LITTLE_ENDIAN);
    if (r < 0)
        return -1;
    if (r > n) {
        PyErr_SetString(PyExc_OverflowError, "fptmflint: size");
        return -1;
    }
    *ext = (BUF[w][n - 1] & 0x80) ? 0xff : 0x00;
    return n;
}
static Py_ssize_t next_nonfill(const unsigned char *b, Py_ssize_t len, Py_ssize_t from, unsigned char fill,
                               unsigned char ext)
{
    Py_ssize_t i = from;
    uint64_t f8 = fill ? ~(uint64_t)0 : 0;
    while (i < len && (i & 7)) {
        if (b[i] != fill)
            return i;
        i++;
    }
    while (i + 8 <= len) {
        uint64_t x;
        memcpy(&x, b + i, 8);
        if (x != f8)
            for (int k = 0; k < 8; k++)
                if (b[i + k] != fill)
                    return i + k;
        i += 8;
    }
    while (i < len) {
        if (b[i] != fill)
            return i;
        i++;
    }
    return ext == fill ? PY_SSIZE_T_MAX : i;
}
static int decode(int w, Py_ssize_t len, unsigned char ext, int s, Py_ssize_t nk, uint64_t *mag, signed char *sgn)
{
    int nwv = (s + 63) / 64 + 1;
    uint64_t carry = 0;
    Py_ssize_t nslots = (Py_ssize_t)((8 * (size_t)len) / (size_t)s) + 2;
    size_t sbytes = (size_t)s >> 3;
    for (Py_ssize_t j = 0; j < nslots; j++) {
        if ((s & 7) == 0) {
            Py_ssize_t nb = next_nonfill(BUF[w], len, (Py_ssize_t)(sbytes * (size_t)j), carry ? 0xff : 0x00, ext);
            Py_ssize_t jn = nb == PY_SSIZE_T_MAX ? nslots : (Py_ssize_t)((size_t)nb / sbytes);
            if (jn > nslots)
                jn = nslots;
            if (jn > j) {
                Py_ssize_t hi = jn < nk ? jn : nk;
                if (j < hi) {
                    memset(mag + (size_t)j * nwv, 0, sizeof(uint64_t) * (size_t)nwv * (size_t)(hi - j));
                    memset(sgn + j, 0, (size_t)(hi - j));
                }
                j = jn - 1;
                continue;
            }
        }
        uint64_t v[SW];
        memset(v, 0, sizeof(v));
        size_t off = (size_t)s * (size_t)j;
        if ((s & 7) == 0) {
            size_t by = off >> 3, sb = (size_t)s >> 3;
            unsigned char fill = 0;
            int uniform = 1;
            unsigned char first = by < (size_t)len ? BUF[w][by] : ext;
            if (first == 0x00 || first == 0xff) {
                fill = first;
                for (size_t i = 0; i < sb; i++) {
                    unsigned char c = by + i < (size_t)len ? BUF[w][by + i] : ext;
                    if (c != fill) {
                        uniform = 0;
                        break;
                    }
                }
            } else {
                uniform = 0;
            }
            if (uniform && ((fill == 0x00 && carry == 0) || (fill == 0xff && carry == 1))) {
                if (j < nk) {
                    for (int k = 0; k < nwv; k++)
                        mag[(size_t)j * nwv + k] = 0;
                    sgn[j] = 0;
                }
                continue;
            }
            unsigned char *vb = (unsigned char *)v;
            for (size_t i = 0; i < sb; i++)
                vb[i] = by + i < (size_t)len ? BUF[w][by + i] : ext;
        } else {
            int rem = s;
            for (int k = 0; k < nwv; k++) {
                int nb = rem >= 64 ? 64 : (rem > 0 ? rem : 0);
                v[k] = nb > 0 ? rd64(BUF[w], (size_t)len, off + 64 * (size_t)k, nb, ext) : 0;
                rem -= 64;
            }
        }
        uint64_t c = carry;
        for (int k = 0; k < nwv && c; k++) {
            v[k] += c;
            c = v[k] == 0 ? 1 : 0;
        }
        int top = s - 1;
        int neg = (int)((v[top >> 6] >> (top & 63)) & 1) || (s < 64 * nwv && ((v[s >> 6] >> (s & 63)) & 1));
        uint64_t m[SW];
        if (neg) {
            uint64_t br = 0;
            for (int k = 0; k < nwv; k++) {
                uint64_t two = (k == (s >> 6)) ? (((uint64_t)1) << (s & 63)) : 0;
                u128 t = (u128)two - v[k] - br;
                m[k] = (uint64_t)t;
                br = (uint64_t)(t >> 64) & 1;
            }
            carry = 1;
        } else {
            for (int k = 0; k < nwv; k++)
                m[k] = v[k];
            carry = 0;
        }
        int nz = 0;
        for (int k = nwv - 1; k >= 0; k--)
            if (m[k]) {
                nz = 1;
                break;
            }
        if (j < nk) {
            for (int k = 0; k < nwv; k++)
                mag[(size_t)j * nwv + k] = m[k];
            sgn[j] = nz ? (neg ? -1 : 1) : 0;
        } else if (nz) {
            return 0;
        }
    }
    return 1;
}
#define DMASK ((uint32_t)0x3fffffff)
typedef struct {
    const digit *d;
    Py_ssize_t nd, fnz;
    int neg;
} tcview;
static inline uint32_t tc_digit(const tcview *t, Py_ssize_t i)
{
    if (i >= t->nd)
        return t->neg ? DMASK : 0;
    uint32_t x = (uint32_t)t->d[i];
    if (!t->neg)
        return x;
    if (i < t->fnz)
        return 0;
    if (i == t->fnz)
        return (~x + 1) & DMASK;
    return ~x & DMASK;
}
static void slot_bits(const tcview *t, size_t b0, int s, uint64_t *v, int nwv)
{
    memset(v, 0, sizeof(uint64_t) * (size_t)nwv);
    Py_ssize_t i = (Py_ssize_t)(b0 / 30);
    int off = (int)(b0 % 30);
    uint64_t x = (uint64_t)(tc_digit(t, i) >> off);
    int avail = 30 - off, got = 0;
    while (got < s) {
        int take = avail < s - got ? avail : s - got;
        uint64_t chunk = x & ((((uint64_t)1) << take) - 1);
        int w = got >> 6, sh = got & 63;
        v[w] |= chunk << sh;
        if (sh + take > 64)
            v[w + 1] |= chunk >> (64 - sh);
        got += take;
        i++;
        x = tc_digit(t, i);
        avail = 30;
    }
}
static int decode_digits(PyObject *o, int s, Py_ssize_t nk, uint64_t *mag, signed char *sgn)
{
    const PyLongObject *L = (const PyLongObject *)o;
    uintptr_t tag = L->long_value.lv_tag;
    tcview t;
    t.d = L->long_value.ob_digit;
    t.nd = (tag & _PyLong_SIGN_MASK) == 1 ? 0 : (Py_ssize_t)(tag >> _PyLong_NON_SIZE_BITS);
    t.neg = (tag & _PyLong_SIGN_MASK) == 2;
    t.fnz = 0;
    if (t.neg)
        while (t.fnz < t.nd && t.d[t.fnz] == 0)
            t.fnz++;
    int nwv = (s + 63) / 64 + 1;
    uint64_t carry = 0;
    uint32_t ext = t.neg ? DMASK : 0;
    Py_ssize_t nslots = (Py_ssize_t)((30 * (size_t)t.nd) / (size_t)s) + 2;
    if (nslots < nk)
        nslots = nk;
    for (Py_ssize_t j = 0; j < nslots; j++) {
        uint32_t fill = carry ? DMASK : 0;
        Py_ssize_t i = (Py_ssize_t)(((size_t)s * (size_t)j) / 30);
        while (i < t.nd && tc_digit(&t, i) == fill)
            i++;
        Py_ssize_t jn;
        if (i >= t.nd)
            jn = ext == fill ? nslots : (Py_ssize_t)((30 * (size_t)t.nd) / (size_t)s);
        else
            jn = (Py_ssize_t)((30 * (size_t)i) / (size_t)s);
        if (jn > nslots)
            jn = nslots;
        if (jn > j) {
            Py_ssize_t hi = jn < nk ? jn : nk;
            if (j < hi) {
                memset(mag + (size_t)j * nwv, 0, sizeof(uint64_t) * (size_t)nwv * (size_t)(hi - j));
                memset(sgn + j, 0, (size_t)(hi - j));
            }
            j = jn - 1;
            continue;
        }
        uint64_t v[SW];
        slot_bits(&t, (size_t)s * (size_t)j, s, v, nwv);
        uint64_t c = carry;
        for (int k = 0; k < nwv && c; k++) {
            v[k] += c;
            c = v[k] == 0 ? 1 : 0;
        }
        int top = s - 1;
        int neg = (int)((v[top >> 6] >> (top & 63)) & 1) || (s < 64 * nwv && ((v[s >> 6] >> (s & 63)) & 1));
        uint64_t m[SW];
        if (neg) {
            uint64_t br = 0;
            for (int k = 0; k < nwv; k++) {
                uint64_t two = (k == (s >> 6)) ? (((uint64_t)1) << (s & 63)) : 0;
                u128 tt = (u128)two - v[k] - br;
                m[k] = (uint64_t)tt;
                br = (uint64_t)(tt >> 64) & 1;
            }
            carry = 1;
        } else {
            for (int k = 0; k < nwv; k++)
                m[k] = v[k];
            carry = 0;
        }
        int nz = 0;
        for (int k = nwv - 1; k >= 0; k--)
            if (m[k]) {
                nz = 1;
                break;
            }
        if (j < nk) {
            for (int k = 0; k < nwv; k++)
                mag[(size_t)j * nwv + k] = m[k];
            sgn[j] = nz ? (neg ? -1 : 1) : 0;
        } else if (nz) {
            return 0;
        }
    }
    return 1;
}
static int fits_s(const uint64_t *W, int nw, int s)
{
    uint64_t ext = (W[nw - 1] >> 63) ? ~(uint64_t)0 : 0;
    for (int b = s - 1; b < 64 * nw; ) {
        int w = b >> 6, sft = b & 63;
        uint64_t mask = ~(uint64_t)0 << sft;
        if ((W[w] & mask) != (ext & mask))
            return 0;
        b = 64 * (w + 1);
    }
    return 1;
}
static void add_abs(uint64_t *acc, int na, const uint64_t *W, int nw)
{
    uint64_t neg = W[nw - 1] >> 63;
    uint64_t m[NWD];
    if (neg) {
        uint64_t c = 1;
        for (int k = 0; k < nw; k++) {
            uint64_t x = ~W[k] + c;
            c = (c && x == 0) ? 1 : 0;
            m[k] = x;
        }
    } else {
        for (int k = 0; k < nw; k++)
            m[k] = W[k];
    }
    u128 c = 0;
    for (int k = 0; k < na; k++) {
        if (k >= nw && c == 0)
            break;
        u128 t = (u128)acc[k] + (k < nw ? m[k] : 0) + c;
        acc[k] = (uint64_t)t;
        c = t >> 64;
    }
}
static void put_words(uint64_t *U, size_t off, const uint64_t *T, int s)
{
    int nwf = s >> 6, rb = s & 63;
    for (int k = 0; k <= nwf; k++) {
        uint64_t x = T[k];
        if (k == nwf) {
            if (rb == 0)
                break;
            x &= (((uint64_t)1) << rb) - 1;
        }
        size_t p = off + 64 * (size_t)k;
        size_t w = p >> 6;
        int sft = (int)(p & 63);
        U[w] |= x << sft;
        if (sft)
            U[w + 1] |= x >> (64 - sft);
    }
}
static void sar_words(const uint64_t *W, int nw, int sh, uint64_t *F)
{
    uint64_t ext = (W[nw - 1] >> 63) ? ~(uint64_t)0 : 0;
    int ws = sh >> 6, bs = sh & 63;
    for (int i = 0; i < nw; i++) {
        int a = i + ws;
        uint64_t x0 = a < nw ? W[a] : ext, x1 = a + 1 < nw ? W[a + 1] : ext;
        F[i] = bs ? ((x0 >> bs) | (x1 << (64 - bs))) : x0;
    }
}
typedef struct {
    u128 lo;
    int64_t hi;
} acc192;
typedef struct {
    acc192 p1, p2, p3;
} acc3;
typedef struct {
    Py_ssize_t j;
    int64_t r, i, s;
} term;
typedef struct {
    Py_ssize_t j;
    i128 r, i;
} bterm;
typedef struct {
    uint64_t re[4], im[4];
} bacc;
static acc3 *ACC;
static size_t ACCCAP;
static bacc *BIG;
static size_t BIGCAP;
static term *TA, *TB;
static size_t TACAP, TBCAP;
static bterm *GA, *GB;
static size_t GACAP, GBCAP;
static int BUSY = 0;
static inline void acc_add(acc192 *a, i128 p)
{
    u128 old = a->lo;
    a->lo += (u128)p;
    a->hi += (p < 0 ? -1 : 0) + (a->lo < old ? 1 : 0);
}
static inline acc192 acc_sub(acc192 a, acc192 b)
{
    acc192 r;
    r.lo = a.lo - b.lo;
    r.hi = a.hi - b.hi - (a.lo < b.lo ? 1 : 0);
    return r;
}
static inline void u128mul(u128 a, u128 b, uint64_t o[4])
{
    uint64_t a0 = (uint64_t)a, a1 = (uint64_t)(a >> 64), b0 = (uint64_t)b, b1 = (uint64_t)(b >> 64);
    u128 p00 = (u128)a0 * b0, p01 = (u128)a0 * b1, p10 = (u128)a1 * b0, p11 = (u128)a1 * b1;
    u128 mid = (p00 >> 64) + (uint64_t)p01 + (uint64_t)p10;
    u128 hi = (mid >> 64) + (p01 >> 64) + (p10 >> 64) + (uint64_t)p11;
    o[0] = (uint64_t)p00;
    o[1] = (uint64_t)mid;
    o[2] = (uint64_t)hi;
    o[3] = (uint64_t)(hi >> 64) + (uint64_t)(p11 >> 64);
}
static inline void neg256(uint64_t w[4])
{
    uint64_t c = 1;
    for (int k = 0; k < 4; k++) {
        uint64_t x = ~w[k] + c;
        c = (c && x == 0) ? 1 : 0;
        w[k] = x;
    }
}
static inline void add256(uint64_t a[4], const uint64_t b[4])
{
    u128 c = 0;
    for (int k = 0; k < 4; k++) {
        u128 t = (u128)a[k] + b[k] + c;
        a[k] = (uint64_t)t;
        c = t >> 64;
    }
}
static inline void sub256(uint64_t a[4], const uint64_t b[4])
{
    uint64_t br = 0;
    for (int k = 0; k < 4; k++) {
        u128 t = (u128)a[k] - b[k] - br;
        a[k] = (uint64_t)t;
        br = (uint64_t)(t >> 64) & 1;
    }
}
static inline void mul128s(i128 a, i128 b, uint64_t o[4])
{
    int neg = (a < 0) != (b < 0);
    u128 ua = a < 0 ? (u128)0 - (u128)a : (u128)a;
    u128 ub = b < 0 ? (u128)0 - (u128)b : (u128)b;
    u128mul(ua, ub, o);
    if (neg)
        neg256(o);
}
static inline void big_pair(bacc *g, i128 ar, i128 ai, i128 br, i128 bi)
{
    uint64_t t[4];
    mul128s(ar, br, t);
    add256(g->re, t);
    mul128s(ai, bi, t);
    sub256(g->re, t);
    mul128s(ar, bi, t);
    add256(g->im, t);
    mul128s(ai, br, t);
    add256(g->im, t);
}
static inline int digit128(int w, Py_ssize_t j, int nwv, i128 *out)
{
    int sg = SG[w][j];
    if (!sg) {
        *out = 0;
        return 0;
    }
    const uint64_t *m = MAG[w] + (size_t)j * nwv;
    for (int q = 2; q < nwv; q++)
        if (m[q])
            return -1;
    if (m[1] >> 30)
        return -1;
    u128 v = ((u128)m[1] << 64) | m[0];
    *out = sg < 0 ? -(i128)v : (i128)v;
    return 0;
}
#define SMALLMAX (((i128)1) << 62)
static int split_terms(int w0, int w1, Py_ssize_t nkpos, int nwv, term *T, Py_ssize_t *nt, bterm *G, Py_ssize_t *ng)
{
    Py_ssize_t a = 0, b = 0;
    for (Py_ssize_t j = 0; j < nkpos; j++) {
        if (!SG[w0][j] && !SG[w1][j])
            continue;
        i128 r, i;
        if (digit128(w0, j, nwv, &r) || digit128(w1, j, nwv, &i))
            return -1;
        if (r < SMALLMAX && r > -SMALLMAX && i < SMALLMAX && i > -SMALLMAX) {
            T[a].j = j;
            T[a].r = (int64_t)r;
            T[a].i = (int64_t)i;
            T[a].s = (int64_t)r + (int64_t)i;
            a++;
        } else {
            G[b].j = j;
            G[b].r = r;
            G[b].i = i;
            b++;
        }
    }
    *nt = a;
    *ng = b;
    return 0;
}
static void readpart(const uint64_t *W, int nwd, Py_ssize_t j, int s, int SC, Py_ssize_t nkpos, Py_ssize_t nfpos,
                     const unsigned char *kmap, uint64_t *kacc, uint64_t *dacc, uint64_t *U, uint64_t *B)
{
    if (j < nfpos && kmap[j]) {
        add_abs(kacc, NACC, W, nwd);
        if (j < nkpos) {
            uint64_t Fw[NWD], T[NWD + 2];
            sar_words(W, nwd, SC, Fw);
            uint64_t ext = (Fw[nwd - 1] >> 63) ? ~(uint64_t)0 : 0;
            for (int k = 0; k < NWD + 2; k++)
                T[k] = k < nwd ? Fw[k] : ext;
            put_words(U, (size_t)s * (size_t)j, T, s);
            if (ext) {
                size_t b = (size_t)s * (size_t)(j + 1);
                B[b >> 6] |= ((uint64_t)1) << (b & 63);
            }
        }
    } else {
        add_abs(dacc, NACC, W, nwd);
    }
}
static void words_total(acc192 a, const uint64_t *side, uint64_t *W, int nw)
{
    uint64_t v[4] = {(uint64_t)a.lo, (uint64_t)(a.lo >> 64), (uint64_t)a.hi, a.hi < 0 ? ~(uint64_t)0 : 0};
    if (side)
        add256(v, side);
    uint64_t ext = (v[3] >> 63) ? ~(uint64_t)0 : 0;
    for (int k = 0; k < nw; k++)
        W[k] = k < 4 ? v[k] : ext;
}
static PyObject *mul_impl(PyObject *args)
{
    PyObject *ops[4];
    int s, SC;
    Py_ssize_t nkpos;
    Py_buffer kb;
    if (!PyArg_ParseTuple(args, "OOOOiiny*", &ops[0], &ops[1], &ops[2], &ops[3], &s, &SC, &nkpos, &kb))
        return NULL;
    PyObject *ret = Py_None;
    Py_INCREF(ret);
    Py_ssize_t nfpos = kb.len;
    const unsigned char *kmap = (const unsigned char *)kb.buf;
    if (s < 16 || s > MAXS || SC < 1 || SC >= s - 1 || nkpos < 1 || nfpos < 2 * nkpos - 1)
        goto done;
    {
        int nwv = (s + 63) / 64 + 1;
        for (int w = 0; w < 4; w++) {
            if (!grow((void **)&MAG[w], &MAGCAP[w], sizeof(uint64_t) * (size_t)nwv * (size_t)nkpos) ||
                !grow((void **)&SG[w], &SGCAP[w], (size_t)nkpos)) {
                Py_DECREF(ret);
                ret = PyErr_NoMemory();
                goto done;
            }
            if (PyLong_CheckExact(ops[w])) {
                if (decode_digits(ops[w], s, nkpos, MAG[w], SG[w]) != 1)
                    goto done;
                continue;
            }
            unsigned char ext;
            Py_ssize_t len = get_bytes(ops[w], w, (Py_ssize_t)(((size_t)s * (size_t)nkpos) / 8 + 16), &ext);
            if (len < 0) {
                PyErr_Clear();
                goto done;
            }
            if (decode(w, len, ext, s, nkpos, MAG[w], SG[w]) != 1)
                goto done;
        }
        if (!grow((void **)&TA, &TACAP, sizeof(term) * (size_t)nkpos) ||
            !grow((void **)&TB, &TBCAP, sizeof(term) * (size_t)nkpos) ||
            !grow((void **)&GA, &GACAP, sizeof(bterm) * (size_t)nkpos) ||
            !grow((void **)&GB, &GBCAP, sizeof(bterm) * (size_t)nkpos)) {
            Py_DECREF(ret);
            ret = PyErr_NoMemory();
            goto done;
        }
        Py_ssize_t na, nb, ga, gb;
        if (split_terms(0, 1, nkpos, nwv, TA, &na, GA, &ga) || split_terms(2, 3, nkpos, nwv, TB, &nb, GB, &gb))
            goto done;
        Py_ssize_t amin = PY_SSIZE_T_MAX, amax = -1, bmin = PY_SSIZE_T_MAX, bmax = -1;
        if (na) { amin = TA[0].j; amax = TA[na - 1].j; }
        if (ga) { if (GA[0].j < amin) amin = GA[0].j; if (GA[ga - 1].j > amax) amax = GA[ga - 1].j; }
        if (nb) { bmin = TB[0].j; bmax = TB[nb - 1].j; }
        if (gb) { if (GB[0].j < bmin) bmin = GB[0].j; if (GB[gb - 1].j > bmax) bmax = GB[gb - 1].j; }
        Py_ssize_t jlo = 0, jhi = -1;
        if (amax >= 0 && bmax >= 0) {
            jlo = amin + bmin;
            jhi = amax + bmax;
        }
        int side = (ga || gb) && jhi >= jlo;
        if (jhi >= jlo) {
            if (!grow((void **)&ACC, &ACCCAP, sizeof(acc3) * (size_t)(jhi + 1)) ||
                (side && !grow((void **)&BIG, &BIGCAP, sizeof(bacc) * (size_t)(jhi + 1)))) {
                Py_DECREF(ret);
                ret = PyErr_NoMemory();
                goto done;
            }
            memset(ACC + jlo, 0, sizeof(acc3) * (size_t)(jhi - jlo + 1));
            for (Py_ssize_t p = 0; p < na; p++) {
                acc3 *base = ACC + TA[p].j;
                int64_t ar = TA[p].r, ai = TA[p].i, as = TA[p].s;
                for (Py_ssize_t q = 0; q < nb; q++) {
                    acc3 *t = base + TB[q].j;
                    acc_add(&t->p1, (i128)ar * TB[q].r);
                    acc_add(&t->p2, (i128)ai * TB[q].i);
                    acc_add(&t->p3, (i128)as * TB[q].s);
                }
            }
            if (side) {
                memset(BIG + jlo, 0, sizeof(bacc) * (size_t)(jhi - jlo + 1));
                for (Py_ssize_t p = 0; p < ga; p++) {
                    for (Py_ssize_t q = 0; q < nb; q++)
                        big_pair(BIG + GA[p].j + TB[q].j, GA[p].r, GA[p].i, (i128)TB[q].r, (i128)TB[q].i);
                    for (Py_ssize_t q = 0; q < gb; q++)
                        big_pair(BIG + GA[p].j + GB[q].j, GA[p].r, GA[p].i, GB[q].r, GB[q].i);
                }
                for (Py_ssize_t p = 0; p < na; p++)
                    for (Py_ssize_t q = 0; q < gb; q++)
                        big_pair(BIG + TA[p].j + GB[q].j, (i128)TA[p].r, (i128)TA[p].i, GB[q].r, GB[q].i);
            }
        }
        size_t pwd = ((size_t)s * (size_t)nkpos + 63) / 64 + 3;
        if (!grow((void **)&OUTB, &OUTCAP, 4 * pwd * sizeof(uint64_t))) {
            Py_DECREF(ret);
            ret = PyErr_NoMemory();
            goto done;
        }
        uint64_t *Ur = (uint64_t *)OUTB, *Br_ = Ur + pwd, *Ui = Br_ + pwd, *Bi_ = Ui + pwd;
        memset(OUTB, 0, 4 * pwd * sizeof(uint64_t));
        uint64_t kre[NACC], dre[NACC], kim[NACC], dim[NACC];
        memset(kre, 0, sizeof(kre));
        memset(dre, 0, sizeof(dre));
        memset(kim, 0, sizeof(kim));
        memset(dim, 0, sizeof(dim));
        int nwd = (s + 63) / 64 + 2;
        int nw = nwd > 5 ? nwd : 5;
        for (Py_ssize_t j = jlo; j <= jhi; j++) {
            acc3 *t = ACC + j;
            int znum = !t->p1.lo && !t->p1.hi && !t->p2.lo && !t->p2.hi && !t->p3.lo && !t->p3.hi;
            const bacc *g = side ? BIG + j : NULL;
            int zbig = !g || (!(g->re[0] | g->re[1] | g->re[2] | g->re[3]) && !(g->im[0] | g->im[1] | g->im[2] | g->im[3]));
            if (znum && zbig)
                continue;
            uint64_t Wr[NWD + 4], Wi[NWD + 4];
            words_total(acc_sub(t->p1, t->p2), g ? g->re : NULL, Wr, nw);
            words_total(acc_sub(acc_sub(t->p3, t->p1), t->p2), g ? g->im : NULL, Wi, nw);
            if (!fits_s(Wr, nw, s) || !fits_s(Wi, nw, s))
                goto done;
            readpart(Wr, nwd, j, s, SC, nkpos, nfpos, kmap, kre, dre, Ur, Br_);
            readpart(Wi, nwd, j, s, SC, nkpos, nfpos, kmap, kim, dim, Ui, Bi_);
        }
        for (int part = 0; part < 2; part++) {
            uint64_t *Uq = part ? Ui : Ur, *Bq = part ? Bi_ : Br_;
            uint64_t br = 0;
            for (size_t k = 0; k < pwd; k++) {
                u128 tt = (u128)Uq[k] - Bq[k] - br;
                Uq[k] = (uint64_t)tt;
                br = (uint64_t)(tt >> 64) & 1;
            }
        }
        size_t outbytes = pwd * sizeof(uint64_t);
        PyObject *Pr = PyLong_FromNativeBytes(Ur, outbytes, Py_ASNATIVEBYTES_LITTLE_ENDIAN);
        PyObject *Pi = Pr ? PyLong_FromNativeBytes(Ui, outbytes, Py_ASNATIVEBYTES_LITTLE_ENDIAN) : NULL;
        PyObject *K1 = Pi ? PyLong_FromUnsignedNativeBytes(kre, sizeof(kre), Py_ASNATIVEBYTES_LITTLE_ENDIAN) : NULL;
        PyObject *D1 = K1 ? PyLong_FromUnsignedNativeBytes(dre, sizeof(dre), Py_ASNATIVEBYTES_LITTLE_ENDIAN) : NULL;
        PyObject *K2 = D1 ? PyLong_FromUnsignedNativeBytes(kim, sizeof(kim), Py_ASNATIVEBYTES_LITTLE_ENDIAN) : NULL;
        PyObject *D2 = K2 ? PyLong_FromUnsignedNativeBytes(dim, sizeof(dim), Py_ASNATIVEBYTES_LITTLE_ENDIAN) : NULL;
        Py_DECREF(ret);
        if (!D2) {
            Py_XDECREF(Pr);
            Py_XDECREF(Pi);
            Py_XDECREF(K1);
            Py_XDECREF(D1);
            Py_XDECREF(K2);
            ret = NULL;
            goto done;
        }
        ret = Py_BuildValue("(NNNNNN)", Pr, Pi, K1, D1, K2, D2);
    }
done:
    PyBuffer_Release(&kb);
    return ret;
}
static PyObject *fk_mul(PyObject *self, PyObject *args)
{
    if (BUSY)
        Py_RETURN_NONE;
    BUSY = 1;
    PyObject *r = mul_impl(args);
    BUSY = 0;
    return r;
}
static PyObject *fk_digits(PyObject *self, PyObject *args)
{
    PyObject *v;
    int s, path;
    Py_ssize_t nk;
    if (!PyArg_ParseTuple(args, "Oini", &v, &s, &nk, &path))
        return NULL;
    if (s < 16 || s > MAXS || nk < 1 || !PyLong_Check(v))
        Py_RETURN_NONE;
    int nwv = (s + 63) / 64 + 1;
    uint64_t *mag = malloc(sizeof(uint64_t) * (size_t)nwv * (size_t)nk);
    signed char *sg = malloc((size_t)nk);
    int r;
    if (path == 0 && PyLong_CheckExact(v)) {
        r = decode_digits(v, s, nk, mag, sg);
    } else {
        unsigned char ext;
        Py_ssize_t len = get_bytes(v, 0, (Py_ssize_t)(((size_t)s * (size_t)nk) / 8 + 16), &ext);
        if (len < 0) {
            free(mag);
            free(sg);
            return NULL;
        }
        r = decode(0, len, ext, s, nk, mag, sg);
    }
    PyObject *out = NULL;
    if (r == 1) {
        out = PyList_New(nk);
        for (Py_ssize_t j = 0; j < nk && out; j++) {
            PyObject *x = PyLong_FromUnsignedNativeBytes(mag + (size_t)j * nwv, (size_t)nwv * 8,
                                                         Py_ASNATIVEBYTES_LITTLE_ENDIAN);
            if (x && sg[j] < 0) {
                PyObject *y = PyNumber_Negative(x);
                Py_DECREF(x);
                x = y;
            }
            if (!x) {
                Py_DECREF(out);
                out = NULL;
                break;
            }
            PyList_SET_ITEM(out, j, x);
        }
    } else {
        out = Py_None;
        Py_INCREF(out);
    }
    free(mag);
    free(sg);
    return out;
}
static PyMethodDef Methods[] = {
    {"mul", fk_mul, METH_VARARGS, "fastptm core, one-word convolution: (Pr, Pi, kre, dre, kim, dim) or None"},
    {"digits", fk_digits, METH_VARARGS, "balanced digits (test hook)"},
    {NULL, NULL, 0, NULL}};
static struct PyModuleDef Module = {PyModuleDef_HEAD_INIT, "_fptmkern", NULL, -1, Methods, NULL, NULL, NULL, NULL};
PyMODINIT_FUNC PyInit__fptmkern(void) { return PyModule_Create(&Module); }
