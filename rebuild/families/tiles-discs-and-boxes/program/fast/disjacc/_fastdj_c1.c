#define PY_SSIZE_T_CLEAN 
#include <Python.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
typedef __int128 i128;
static const int64_t LIM = (int64_t)1 << 62;
static int decode(const unsigned char *b, Py_ssize_t nslots, int nb, const int32_t *kept, int nk, int64_t *out)
{
    int ki = 0;
    for (Py_ssize_t j = 0; j < nslots; j++) {
        const unsigned char *s = b + (Py_ssize_t)nb * j;
        int is_kept = (ki < nk && kept[ki] == j);
        unsigned char top = s[nb - 1];
        int neg;
        if (top == 0x80)
            neg = 0;
        else if (top == 0x7f)
            neg = 1;
        else
            return -1;
        unsigned char fill = neg ? 0xff : 0x00;
        for (int t = 8; t < nb - 1; t++)
            if (s[t] != fill)
                return -1;
        uint64_t lo;
        memcpy(&lo, s, 8);
        int64_t d;
        if (!neg) {
            if (lo >= (uint64_t)LIM)
                return -1;
            d = (int64_t)lo;
        } else {
            if (lo <= (uint64_t)0 - (uint64_t)LIM)
                return -1;
            d = (int64_t)lo;
        }
        if (is_kept) {
            out[ki++] = d;
        } else if (d != 0) {
            return -1;
        }
    }
    return ki == nk ? 0 : -1;
}
static inline i128 iabs128(i128 v) { return v < 0 ? -v : v; }
static PyObject *dj_run(PyObject *self, PyObject *args)
{
    PyObject *raws, *clsids;
    Py_ssize_t nslots;
    int nb;
    Py_buffer kb, rb, cb;
    if (!PyArg_ParseTuple(args, "Oniy*y*y*O", &raws, &nslots, &nb, &kb, &rb, &cb, &clsids))
        return NULL;
    PyObject *res = NULL;
    int64_t *dig = NULL;
    if (!PyList_Check(raws) || !PyList_Check(clsids) || nb < 9 || (kb.len % 4) != 0) {
        PyErr_SetString(PyExc_ValueError, "fastdj: bad arguments");
        goto done;
    }
    Py_ssize_t nc = PyList_GET_SIZE(clsids);
    int nk = (int)(kb.len / 4);
    const int32_t *kept = (const int32_t *)kb.buf;
    if (PyList_GET_SIZE(raws) != nc * 10 || rb.len != nc * 5 * 16 || cb.len != nc || nk < 1 || kept[0] != 0) {
        PyErr_SetString(PyExc_ValueError, "fastdj: sizes");
        goto done;
    }
    dig = (int64_t *)malloc(sizeof(int64_t) * (size_t)(nc * 10 * nk + 1));
    if (!dig) {
        PyErr_NoMemory();
        goto done;
    }
    for (Py_ssize_t m = 0; m < nc * 10; m++) {
        PyObject *o = PyList_GET_ITEM(raws, m);
        if (!PyBytes_Check(o) || PyBytes_GET_SIZE(o) != (Py_ssize_t)nb * nslots) {
            PyErr_SetString(PyExc_ValueError, "fastdj: raw size");
            goto done;
        }
        if (decode((const unsigned char *)PyBytes_AS_STRING(o), nslots, nb, kept, nk, dig + m * nk) != 0) {
            Py_INCREF(Py_None);
            res = Py_None;
            goto done;
        }
    }
    {
        const unsigned char *cm = (const unsigned char *)cb.buf;
        const unsigned char *rp = (const unsigned char *)rb.buf;
        PyObject *bad = PyList_New(0);
        if (!bad)
            goto done;
        long long npairs = 0;
        for (Py_ssize_t i = 0; i < nc; i++) {
            for (Py_ssize_t j = i + 1; j < nc; j++) {
                npairs++;
                for (int partner = 0; partner < 2; partner++) {
                    int sep = 0;
                    for (int k = 0; k < 5; k++) {
                        if (k >= 2) {
                            int bit = 1 << (k - 2);
                            if (((cm[i] & bit) != 0) != ((cm[j] & bit) != 0))
                                continue;
                        }
                        int add = partner && k >= 2;
                        const int64_t *ar = dig + ((i * 5 + k) * 2) * nk, *ai = ar + nk;
                        const int64_t *br = dig + ((j * 5 + k) * 2) * nk, *bi = br + nk;
                        i128 L = 0, r0 = 0, i0 = 0;
                        for (int t = 0; t < nk; t++) {
                            i128 dr = add ? (i128)ar[t] + br[t] : (i128)ar[t] - br[t];
                            i128 di = add ? (i128)ai[t] + bi[t] : (i128)ai[t] - bi[t];
                            i128 adr = iabs128(dr), adi = iabs128(di);
                            if (t == 0) {
                                r0 = adr;
                                i0 = adi;
                            }
                            L += adr + adi;
                        }
                        i128 lo = (r0 > i0 ? r0 : i0) - (L - r0 - i0);
                        i128 ra, rbv;
                        memcpy(&ra, rp + (i * 5 + k) * 16, 16);
                        memcpy(&rbv, rp + (j * 5 + k) * 16, 16);
                        if (lo > ra + rbv) {
                            sep = 1;
                            break;
                        }
                    }
                    if (!sep) {
                        PyObject *t3 = PyTuple_Pack(3, PyList_GET_ITEM(clsids, i), PyList_GET_ITEM(clsids, j),
                                                    partner ? Py_True : Py_False);
                        if (!t3 || PyList_Append(bad, t3) != 0) {
                            Py_XDECREF(t3);
                            Py_DECREF(bad);
                            goto done;
                        }
                        Py_DECREF(t3);
                    }
                }
            }
        }
        res = Py_BuildValue("(LN)", npairs, bad);
    }
done:
    free(dig);
    PyBuffer_Release(&kb);
    PyBuffer_Release(&rb);
    PyBuffer_Release(&cb);
    return res;
}
static PyMethodDef Methods[] = {
    {"run", dj_run, METH_VARARGS, "pair loop of ptm_adisc_v1.disjoint: None or (npairs, bad)"},
    {NULL, NULL, 0, NULL}};
static struct PyModuleDef Mod = {PyModuleDef_HEAD_INIT, "_fastdj", NULL, -1, Methods};
PyMODINIT_FUNC PyInit__fastdj(void) { return PyModule_Create(&Mod); }
