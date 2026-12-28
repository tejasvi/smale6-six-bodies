#define PY_SSIZE_T_CLEAN 
#include <Python.h>
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
static int fmt_ok(const char *f, const char *fmt0)
{
    if (!f)
        return 0;
    if (f[0] == '=' || f[0] == '<' || f[0] == '@')
        f++;
    if (strcmp(fmt0, "q") == 0)
        return strcmp(f, "q") == 0 || strcmp(f, "l") == 0;
    return strcmp(f, fmt0) == 0;
}
static int getbuf(PyObject *o, Py_buffer *b, int writable, const char *fmt0, Py_ssize_t itemsize)
{
    if (PyObject_GetBuffer(o, b, (writable ? PyBUF_WRITABLE : 0) | PyBUF_FORMAT | PyBUF_C_CONTIGUOUS) < 0)
        return -1;
    if (b->itemsize != itemsize || !fmt_ok(b->format, fmt0)) {
        PyBuffer_Release(b);
        PyErr_SetString(PyExc_TypeError, "_fastfit: buffer of the wrong type");
        return -1;
    }
    return 0;
}
#define BLK 256
static PyObject *ff_peval3(PyObject *self, PyObject *args)
{
    PyObject *o[12];
    if (!PyArg_ParseTuple(args, "OOOOOOOOOOOO", &o[0], &o[1], &o[2], &o[3], &o[4], &o[5], &o[6], &o[7], &o[8], &o[9],
                          &o[10], &o[11]))
        return NULL;
    Py_buffer b[12];
    const char *fm[12] = {"Zd", "d", "d", "q", "q", "q", "d", "d", "d", "d", "d", "d"};
    Py_ssize_t isz[12] = {16, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8};
    int got = 0;
    PyObject *res = NULL;
    for (; got < 12; got++)
        if (getbuf(o[got], &b[got], got == 0, fm[got], isz[got]) < 0)
            goto done;
    {
        Py_ssize_t n = b[0].len / 16, K = b[1].len / 8;
        if (b[2].len / 8 != K || b[3].len / 8 != K || b[4].len / 8 != K || b[5].len / 8 != K || n <= 0) {
            PyErr_SetString(PyExc_ValueError, "_fastfit.peval3: length mismatch");
            goto done;
        }
        Py_ssize_t rows[3] = {b[6].len / 8 / n, b[8].len / 8 / n, b[10].len / 8 / n};
        for (int a = 0; a < 3; a++)
            if (b[6 + 2 * a].len != rows[a] * n * 8 || b[7 + 2 * a].len != rows[a] * n * 8) {
                PyErr_SetString(PyExc_ValueError, "_fastfit.peval3: power rows");
                goto done;
            }
        const double *cr = b[1].buf, *ci = b[2].buf;
        const int64_t *e[3] = {b[3].buf, b[4].buf, b[5].buf};
        const double *Pr[3] = {b[6].buf, b[8].buf, b[10].buf}, *Pi[3] = {b[7].buf, b[9].buf, b[11].buf};
        for (Py_ssize_t k = 0; k < K; k++) {
            if (!isfinite(cr[k]) || !isfinite(ci[k]))
                goto none;
            for (int a = 0; a < 3; a++)
                if (e[a][k] < 0 || e[a][k] >= rows[a]) {
                    PyErr_SetString(PyExc_ValueError, "_fastfit.peval3: exponent outside the power rows");
                    goto done;
                }
        }
        double *out = b[0].buf;
        double ar[BLK], ai[BLK];
        for (Py_ssize_t i0 = 0; i0 < n; i0 += BLK) {
            Py_ssize_t m = n - i0 < BLK ? n - i0 : BLK;
            for (Py_ssize_t j = 0; j < m; j++)
                ar[j] = ai[j] = 0.0;
            for (Py_ssize_t k = 0; k < K; k++) {
                const double c_r = cr[k], c_i = ci[k];
                const double *p0r = Pr[0] + e[0][k] * n + i0, *p0i = Pi[0] + e[0][k] * n + i0;
                const double *p1r = Pr[1] + e[1][k] * n + i0, *p1i = Pi[1] + e[1][k] * n + i0;
                const double *p2r = Pr[2] + e[2][k] * n + i0, *p2i = Pi[2] + e[2][k] * n + i0;
                for (Py_ssize_t j = 0; j < m; j++) {
                    double tr = fma(c_r, p0r[j], -(c_i * p0i[j]));
                    double ti = fma(c_r, p0i[j], c_i * p0r[j]);
                    double ur = fma(tr, p1r[j], -(ti * p1i[j]));
                    double ui = fma(tr, p1i[j], ti * p1r[j]);
                    double vr = fma(ur, p2r[j], -(ui * p2i[j]));
                    double vi = fma(ur, p2i[j], ui * p2r[j]);
                    ar[j] = ar[j] + vr;
                    ai[j] = ai[j] + vi;
                }
            }
            for (Py_ssize_t j = 0; j < m; j++) {
                out[2 * (i0 + j)] = ar[j];
                out[2 * (i0 + j) + 1] = ai[j];
            }
        }
        res = Py_True;
        Py_INCREF(res);
        goto done;
    }
none:
    res = Py_None;
    Py_INCREF(res);
done:
    for (int q = 0; q < got; q++)
        PyBuffer_Release(&b[q]);
    return res;
}
static PyObject *ff_allfinite(PyObject *self, PyObject *args)
{
    PyObject *o;
    if (!PyArg_ParseTuple(args, "O", &o))
        return NULL;
    Py_buffer b;
    if (getbuf(o, &b, 0, "d", 8) < 0)
        return NULL;
    const double *x = b.buf;
    Py_ssize_t n = b.len / 8;
    int ok = 1;
    for (Py_ssize_t i = 0; i < n && ok; i++)
        ok = isfinite(x[i]);
    PyBuffer_Release(&b);
    return PyBool_FromLong(ok);
}
static void put_mag(unsigned char *dst, int nb, double ay, uint64_t L[4])
{
    uint64_t w[4] = {0, 0, 0, 0};
    if (ay < 18446744073709551616.0) {
        w[0] = (uint64_t)ay;
    } else {
        int E;
        double f = frexp(ay, &E);
        uint64_t m = (uint64_t)ldexp(f, 53);
        int sh = E - 53;
        int q = sh / 64, b = sh % 64;
        w[q] = m << b;
        if (b && q + 1 < 4)
            w[q + 1] = m >> (64 - b);
    }
    for (int k = 0; k < nb; k++)
        dst[k] = (unsigned char)(w[k / 8] >> (8 * (k % 8)));
    u128 c = 0;
    for (int k = 0; k < 4; k++) {
        u128 t = (u128)L[k] + w[k] + c;
        L[k] = (uint64_t)t;
        c = t >> 64;
    }
}
static PyObject *packed(const double *y, const int64_t *idx, Py_ssize_t K, int nb, Py_ssize_t top, unsigned char *pos,
                        unsigned char *neg, uint64_t L[4])
{
    size_t len = (size_t)nb * (size_t)(top + 1);
    memset(pos, 0, len);
    memset(neg, 0, len);
    for (Py_ssize_t k = 0; k < K; k++) {
        if (y[k] == 0.0)
            continue;
        unsigned char *dst = (y[k] < 0 ? neg : pos) + (size_t)nb * (size_t)idx[k];
        put_mag(dst, nb, fabs(y[k]), L);
    }
    PyObject *U = PyLong_FromUnsignedNativeBytes(pos, len, Py_ASNATIVEBYTES_LITTLE_ENDIAN);
    if (!U)
        return NULL;
    PyObject *V = PyLong_FromUnsignedNativeBytes(neg, len, Py_ASNATIVEBYTES_LITTLE_ENDIAN);
    if (!V) {
        Py_DECREF(U);
        return NULL;
    }
    PyObject *P = PyNumber_Subtract(U, V);
    Py_DECREF(U);
    Py_DECREF(V);
    return P;
}
static PyObject *ff_tomodel(PyObject *self, PyObject *args)
{
    PyObject *ore, *oim, *oidx;
    int s, SC, lim_bits;
    if (!PyArg_ParseTuple(args, "OOOiii", &ore, &oim, &oidx, &s, &SC, &lim_bits))
        return NULL;
    if (s % 8 != 0 || s < 64 || s > 2040 || SC < 0 || SC > 1000 || lim_bits < 1 || lim_bits > s - 1 || lim_bits > 250)
        Py_RETURN_NONE;
    Py_buffer bre, bim, bidx;
    if (getbuf(ore, &bre, 0, "d", 8) < 0)
        return NULL;
    if (getbuf(oim, &bim, 0, "d", 8) < 0) {
        PyBuffer_Release(&bre);
        return NULL;
    }
    if (getbuf(oidx, &bidx, 0, "q", 8) < 0) {
        PyBuffer_Release(&bre);
        PyBuffer_Release(&bim);
        return NULL;
    }
    PyObject *res = NULL;
    Py_ssize_t K = bre.len / 8;
    double *y = NULL;
    unsigned char *buf = NULL;
    if (bim.len / 8 != K || bidx.len / 8 != K) {
        PyErr_SetString(PyExc_ValueError, "_fastfit.tomodel: length mismatch");
        goto done;
    }
    {
        const double *vre = bre.buf, *vim = bim.buf;
        const int64_t *idx = bidx.buf;
        const double scale = ldexp(1.0, SC), lim = ldexp(1.0, lim_bits);
        y = malloc(sizeof(double) * (size_t)(2 * K + 1));
        if (!y) {
            PyErr_NoMemory();
            goto done;
        }
        for (Py_ssize_t k = 0; k < 2 * K; k++) {
            double x = (k < K ? vre[k] : vim[k - K]) * scale;
            if (!isfinite(x))
                goto none;
            y[k] = nearbyint(x);
            if (fabs(y[k]) >= lim)
                goto none;
        }
        Py_ssize_t top = 0;
        for (Py_ssize_t k = 0; k < K; k++) {
            if (idx[k] < 0) {
                PyErr_SetString(PyExc_ValueError, "_fastfit.tomodel: negative slot");
                goto done;
            }
            if (idx[k] > top)
                top = idx[k];
        }
        int nb = s / 8;
        size_t len = (size_t)nb * (size_t)(top + 1);
        buf = malloc(2 * len + 16);
        if (!buf) {
            PyErr_NoMemory();
            goto done;
        }
        uint64_t L[4] = {0, 0, 0, 0};
        PyObject *Pr = packed(y, idx, K, nb, top, buf, buf + len, L);
        if (!Pr)
            goto done;
        PyObject *Pi = packed(y + K, idx, K, nb, top, buf, buf + len, L);
        if (!Pi) {
            Py_DECREF(Pr);
            goto done;
        }
        PyObject *Lo = PyLong_FromUnsignedNativeBytes(L, sizeof(L), Py_ASNATIVEBYTES_LITTLE_ENDIAN);
        if (!Lo) {
            Py_DECREF(Pr);
            Py_DECREF(Pi);
            goto done;
        }
        res = PyTuple_Pack(3, Pr, Pi, Lo);
        Py_DECREF(Pr);
        Py_DECREF(Pi);
        Py_DECREF(Lo);
        goto done;
    }
none:
    res = Py_None;
    Py_INCREF(res);
done:
    free(y);
    free(buf);
    PyBuffer_Release(&bre);
    PyBuffer_Release(&bim);
    PyBuffer_Release(&bidx);
    return res;
}
static PyMethodDef Methods[] = {
    {"peval3", ff_peval3, METH_VARARGS, "fused peval3 into out (True) or None"},
    {"allfinite", ff_allfinite, METH_VARARGS, "all values of a float64 buffer finite"},
    {"tomodel", ff_tomodel, METH_VARARGS, "(Pr, Pi, Ls) of to_model or None"},
    {NULL, NULL, 0, NULL}};
static struct PyModuleDef Module = {PyModuleDef_HEAD_INIT, "_fastfit", NULL, -1, Methods, NULL, NULL, NULL, NULL};
PyMODINIT_FUNC PyInit__fastfit(void) { return PyModule_Create(&Module); }
