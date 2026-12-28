#define PY_SSIZE_T_CLEAN 
#include <Python.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
typedef __int128 i128;
typedef unsigned __int128 u128;
#define LBITS 48
#define LMASK ((((uint64_t)1) << LBITS) - 1)
#define MAXS 960
#define SW (MAXS / 64 + 2)
#define MAXL (MAXS / LBITS + 2)
#define MAXD (2 * MAXL)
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
static int64_t *LIM[4];
static size_t LIMCAP[4];
static int *NZ[2];
static size_t NZCAP[2];
static i128 *ACC;
static size_t ACCCAP;
static unsigned char *OUTB;
static size_t OUTCAP;
static int BUSY = 0;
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
        PyErr_SetString(PyExc_TypeError, "fastptm: int expected");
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
        PyErr_SetString(PyExc_OverflowError, "fastptm: size");
        return -1;
    }
    *ext = (BUF[w][n - 1] & 0x80) ? 0xff : 0x00;
    return n;
}
static int decode(int w, Py_ssize_t len, unsigned char ext, int s, Py_ssize_t nk, uint64_t *mag, signed char *sgn,
                  int *maxbits)
{
    int nwv = (s + 63) / 64 + 1;
    uint64_t carry = 0;
    Py_ssize_t nslots = (Py_ssize_t)((8 * (size_t)len) / (size_t)s) + 2;
    for (Py_ssize_t j = 0; j < nslots; j++) {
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
        int bl = 0;
        for (int k = nwv - 1; k >= 0; k--)
            if (m[k]) {
                nz = 1;
                bl = 64 * k + 64 - __builtin_clzll(m[k]);
                break;
            }
        if (j < nk) {
            for (int k = 0; k < nwv; k++)
                mag[(size_t)j * nwv + k] = m[k];
            sgn[j] = nz ? (neg ? -1 : 1) : 0;
            if (bl > *maxbits)
                *maxbits = bl;
        } else if (nz) {
            return 0;
        }
    }
    return 1;
}
static inline uint64_t bits48(const uint64_t *m, int nw, int off)
{
    int w = off >> 6, sft = off & 63;
    uint64_t x = w < nw ? m[w] >> sft : 0;
    if (sft > 16 && w + 1 < nw)
        x |= m[w + 1] << (64 - sft);
    return x & LMASK;
}
static void digits_to_words(const i128 *D, int nd, uint64_t *W, int nw)
{
    memset(W, 0, sizeof(uint64_t) * nw);
    i128 c = 0;
    for (int d = 0; d < nd; d++) {
        i128 v = D[d] + c;
        uint64_t dig = (uint64_t)(v & (i128)LMASK);
        c = v >> LBITS;
        int off = LBITS * d, w = off >> 6, sft = off & 63;
        if (w < nw)
            W[w] |= dig << sft;
        if (sft > 16 && w + 1 < nw)
            W[w + 1] |= dig >> (64 - sft);
    }
    int off = LBITS * nd, w = off >> 6, sft = off & 63;
    uint64_t lo = (uint64_t)c, hi = (uint64_t)(c >> 64), ext = c < 0 ? ~(uint64_t)0 : 0;
    if (sft == 0) {
        if (w < nw)
            W[w] |= lo;
        if (w + 1 < nw)
            W[w + 1] |= hi;
        for (int i = w + 2; i < nw; i++)
            W[i] = ext;
    } else {
        if (w < nw)
            W[w] |= lo << sft;
        if (w + 1 < nw)
            W[w + 1] |= (lo >> (64 - sft)) | (hi << sft);
        if (w + 2 < nw)
            W[w + 2] |= (hi >> (64 - sft)) | (ext << sft);
        for (int i = w + 3; i < nw; i++)
            W[i] = ext;
    }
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
    uint64_t m[SW + 4];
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
static void put_bits(unsigned char *out, size_t off, const uint64_t *T, int s)
{
    for (int b = 0; b < s; b += 8) {
        int nb = s - b >= 8 ? 8 : s - b;
        int w = b >> 6, sft = b & 63;
        uint64_t x = T[w] >> sft;
        if (sft > 56 && w + 1 < SW + 4)
            x |= T[w + 1] << (64 - sft);
        unsigned v = (unsigned)(x & ((1u << nb) - 1));
        size_t bo = off + (size_t)b;
        size_t by = bo >> 3;
        int bsft = (int)(bo & 7);
        out[by] |= (unsigned char)(v << bsft);
        if (bsft + nb > 8)
            out[by + 1] |= (unsigned char)(v >> (8 - bsft));
    }
}
static PyObject *words_to_pylong(const uint64_t *W, int nw, int is_signed)
{
    return is_signed ? PyLong_FromNativeBytes(W, (size_t)nw * 8, Py_ASNATIVEBYTES_LITTLE_ENDIAN)
                     : PyLong_FromUnsignedNativeBytes(W, (size_t)nw * 8, Py_ASNATIVEBYTES_LITTLE_ENDIAN);
}
static PyObject *mul_impl(PyObject *args)
{
    PyObject *ops[4];
    int s, SC;
    Py_ssize_t nkpos;
    Py_buffer kb;
    if (!PyArg_ParseTuple(args, "OOOOiiny*", &ops[0], &ops[1], &ops[2], &ops[3], &s, &SC, &nkpos, &kb))
        return NULL;
    PyObject *ret = NULL;
    Py_ssize_t nfpos = kb.len;
    const unsigned char *kmap = (const unsigned char *)kb.buf;
    if (s < 16 || s > MAXS || SC < 1 || SC >= s - 1 || nkpos < 1 || nfpos < 2 * nkpos - 1) {
        ret = Py_None;
        Py_INCREF(ret);
        goto done;
    }
    int nwv = (s + 63) / 64 + 1;
    static uint64_t *MAG[4];
    static size_t MAGCAP[4];
    static signed char *SG[4];
    static size_t SGCAP[4];
    int maxbits = 0;
    for (int w = 0; w < 4; w++) {
        unsigned char ext;
        Py_ssize_t len = get_bytes(ops[w], w, (Py_ssize_t)(((size_t)s * (size_t)nkpos) / 8 + 16), &ext);
        if (len < 0) {
            PyErr_Clear();
            ret = Py_None;
            Py_INCREF(ret);
            goto done;
        }
        if (!grow((void **)&MAG[w], &MAGCAP[w], sizeof(uint64_t) * (size_t)nwv * (size_t)nkpos) ||
            !grow((void **)&SG[w], &SGCAP[w], (size_t)nkpos)) {
            ret = PyErr_NoMemory();
            goto done;
        }
        int r = decode(w, len, ext, s, nkpos, MAG[w], SG[w], &maxbits);
        if (r != 1) {
            ret = Py_None;
            Py_INCREF(ret);
            goto done;
        }
    }
    int L = (maxbits + LBITS - 1) / LBITS;
    if (L < 1)
        L = 1;
    int nd = 2 * L + 1;
    for (int w = 0; w < 4; w++) {
        if (!grow((void **)&LIM[w], &LIMCAP[w], sizeof(int64_t) * (size_t)L * (size_t)nkpos)) {
            ret = PyErr_NoMemory();
            goto done;
        }
        for (Py_ssize_t j = 0; j < nkpos; j++) {
            int sg = SG[w][j];
            for (int k = 0; k < L; k++) {
                uint64_t u = sg ? bits48(MAG[w] + (size_t)j * nwv, nwv, LBITS * k) : 0;
                LIM[w][(size_t)j * L + k] = sg < 0 ? -(int64_t)u : (int64_t)u;
            }
        }
    }
    for (int g = 0; g < 2; g++)
        if (!grow((void **)&NZ[g], &NZCAP[g], sizeof(int) * (size_t)nkpos)) {
            ret = PyErr_NoMemory();
            goto done;
        }
    int na = 0, nb = 0;
    for (Py_ssize_t j = 0; j < nkpos; j++) {
        if (SG[0][j] || SG[1][j])
            NZ[0][na++] = (int)j;
        if (SG[2][j] || SG[3][j])
            NZ[1][nb++] = (int)j;
    }
    Py_ssize_t nslot = 2 * nkpos - 1;
    if (!grow((void **)&ACC, &ACCCAP, sizeof(i128) * 3 * (size_t)nd * (size_t)nslot)) {
        ret = PyErr_NoMemory();
        goto done;
    }
    memset(ACC, 0, sizeof(i128) * 3 * (size_t)nd * (size_t)nslot);
    {
        int64_t asum[MAXL], bsum[MAXL];
        for (int p = 0; p < na; p++) {
            int ja = NZ[0][p];
            const int64_t *ar = LIM[0] + (size_t)ja * L, *ai = LIM[1] + (size_t)ja * L;
            for (int k = 0; k < L; k++)
                asum[k] = ar[k] + ai[k];
            for (int q = 0; q < nb; q++) {
                int jb = NZ[1][q];
                const int64_t *br = LIM[2] + (size_t)jb * L, *bi = LIM[3] + (size_t)jb * L;
                for (int k = 0; k < L; k++)
                    bsum[k] = br[k] + bi[k];
                i128 *a1 = ACC + (size_t)(ja + jb) * 3 * nd, *a2 = a1 + nd, *a3 = a2 + nd;
                for (int x = 0; x < L; x++) {
                    int64_t x1 = ar[x], x2 = ai[x], x3 = asum[x];
                    for (int y = 0; y < L; y++) {
                        a1[x + y] += (i128)x1 * br[y];
                        a2[x + y] += (i128)x2 * bi[y];
                        a3[x + y] += (i128)x3 * bsum[y];
                    }
                }
            }
        }
    }
    {
        int nwd = (LBITS * nd + 128) / 64 + 2;
        if (nwd > SW + 4)
            nwd = SW + 4;
        if (LBITS * nd + 128 > 64 * (SW + 4)) {
            ret = Py_None;
            Py_INCREF(ret);
            goto done;
        }
        uint64_t kre[SW + 8], dre[SW + 8], kim[SW + 8], dim[SW + 8];
        int nacc = nwd + 2;
        memset(kre, 0, sizeof(kre));
        memset(dre, 0, sizeof(dre));
        memset(kim, 0, sizeof(kim));
        memset(dim, 0, sizeof(dim));
        size_t pw = ((size_t)s * (size_t)nkpos + 63) / 64 + 3;
        if (!grow((void **)&OUTB, &OUTCAP, 4 * pw * sizeof(uint64_t))) {
            ret = PyErr_NoMemory();
            goto done;
        }
        uint64_t *Ur = (uint64_t *)OUTB, *Br = Ur + pw, *Ui = Br + pw, *Bi = Ui + pw;
        memset(OUTB, 0, 4 * pw * sizeof(uint64_t));
        for (Py_ssize_t j = 0; j < nslot; j++) {
            const i128 *a1 = ACC + (size_t)j * 3 * nd, *a2 = a1 + nd, *a3 = a2 + nd;
            int nz = 0;
            for (int k = 0; k < 3 * nd; k++)
                if (a1[k]) {
                    nz = 1;
                    break;
                }
            if (!nz)
                continue;
            i128 Dr[MAXD + 2], Di[MAXD + 2];
            for (int k = 0; k < nd; k++) {
                Dr[k] = a1[k] - a2[k];
                Di[k] = a3[k] - a1[k] - a2[k];
            }
            uint64_t Wr[SW + 4], Wi[SW + 4];
            digits_to_words(Dr, nd, Wr, nwd);
            digits_to_words(Di, nd, Wi, nwd);
            if (!fits_s(Wr, nwd, s) || !fits_s(Wi, nwd, s)) {
                ret = Py_None;
                Py_INCREF(ret);
                goto done;
            }
            int kept = j < nfpos && kmap[j];
            if (kept) {
                add_abs(kre, nacc, Wr, nwd);
                add_abs(kim, nacc, Wi, nwd);
                if (j < nkpos) {
                    for (int part = 0; part < 2; part++) {
                        uint64_t F[SW + 4];
                        sar_words(part ? Wi : Wr, nwd, SC, F);
                        uint64_t T[SW + 4];
                        memset(T, 0, sizeof(T));
                        for (int k = 0; k < nwd; k++)
                            T[k] = F[k];
                        for (int k = nwd; k < SW + 4; k++)
                            T[k] = (F[nwd - 1] >> 63) ? ~(uint64_t)0 : 0;
                        put_words(part ? Ui : Ur, (size_t)s * (size_t)j, T, s);
                        if (F[nwd - 1] >> 63) {
                            size_t b = (size_t)s * (size_t)(j + 1);
                            (part ? Bi : Br)[b >> 6] |= ((uint64_t)1) << (b & 63);
                        }
                    }
                }
            } else {
                add_abs(dre, nacc, Wr, nwd);
                add_abs(dim, nacc, Wi, nwd);
            }
        }
        for (int part = 0; part < 2; part++) {
            uint64_t *U = part ? Ui : Ur, *B = part ? Bi : Br;
            uint64_t br = 0;
            for (size_t k = 0; k < pw; k++) {
                u128 t = (u128)U[k] - B[k] - br;
                U[k] = (uint64_t)t;
                br = (uint64_t)(t >> 64) & 1;
            }
        }
        unsigned char *outr = (unsigned char *)Ur, *outi = (unsigned char *)Ui;
        size_t outbytes = pw * sizeof(uint64_t);
        PyObject *Pr = PyLong_FromNativeBytes(outr, outbytes, Py_ASNATIVEBYTES_LITTLE_ENDIAN);
        PyObject *Pi = Pr ? PyLong_FromNativeBytes(outi, outbytes, Py_ASNATIVEBYTES_LITTLE_ENDIAN) : NULL;
        PyObject *K1 = Pi ? words_to_pylong(kre, nacc, 0) : NULL;
        PyObject *D1 = K1 ? words_to_pylong(dre, nacc, 0) : NULL;
        PyObject *K2 = D1 ? words_to_pylong(kim, nacc, 0) : NULL;
        PyObject *D2 = K2 ? words_to_pylong(dim, nacc, 0) : NULL;
        if (!D2) {
            Py_XDECREF(Pr);
            Py_XDECREF(Pi);
            Py_XDECREF(K1);
            Py_XDECREF(D1);
            Py_XDECREF(K2);
            goto done;
        }
        ret = Py_BuildValue("(NNNNNN)", Pr, Pi, K1, D1, K2, D2);
    }
done:
    PyBuffer_Release(&kb);
    return ret;
}
static PyObject *fp_mul(PyObject *self, PyObject *args)
{
    if (BUSY)
        Py_RETURN_NONE;
    BUSY = 1;
    PyObject *r = mul_impl(args);
    BUSY = 0;
    return r;
}
static PyObject *fp_digits(PyObject *self, PyObject *args)
{
    PyObject *v;
    int s;
    Py_ssize_t nk;
    if (!PyArg_ParseTuple(args, "Oin", &v, &s, &nk))
        return NULL;
    if (s < 16 || s > MAXS || nk < 1)
        Py_RETURN_NONE;
    unsigned char ext;
    Py_ssize_t len = get_bytes(v, 0, (Py_ssize_t)(((size_t)s * (size_t)nk) / 8 + 16), &ext);
    if (len < 0)
        return NULL;
    int nwv = (s + 63) / 64 + 1;
    uint64_t *mag = malloc(sizeof(uint64_t) * nwv * nk);
    signed char *sg = malloc(nk);
    int mb = 0;
    int r = decode(0, len, ext, s, nk, mag, sg, &mb);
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
    {"mul", fp_mul, METH_VARARGS, "exact cm_mul core: (Pr, Pi, kre, dre, kim, dim) or None"},
    {"digits", fp_digits, METH_VARARGS, "balanced digits of a packed integer (test hook)"},
    {NULL, NULL, 0, NULL}};
static struct PyModuleDef Module = {PyModuleDef_HEAD_INIT, "_fastptm", NULL, -1, Methods, NULL, NULL, NULL, NULL};
PyMODINIT_FUNC PyInit__fastptm(void)
{
    return PyModule_Create(&Module);
}
