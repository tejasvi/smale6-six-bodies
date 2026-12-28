/* xgfast.c: exact whole-number replacements for the operations of the quadratic forms (ten complex coefficients at 2^-60, a radius, an order): mul, inv, addE, neg, scal, linL, linQ, U.
   The same results digit by digit; a number that does not fit its fixed width goes to the original Python function.  No floating point.  cc -O2 -shared -fPIC $(python3-config --includes) -o xgfast.so xgfast.c */
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <stdint.h>
#include <string.h>

typedef __int128 i128;
typedef unsigned __int128 u128;
typedef signed _BitInt(256) i256;
typedef unsigned _BitInt(256) u256;
typedef signed _BitInt(512) i512;

typedef struct { int64_t a[10], b[10]; uint64_t r; long o; } G;

static PyObject *s_o, *s_a, *s_b, *s_r, *GQcls = NULL, *noargs, *fb[8];   /* fb = the original functions: mul inv addE neg scal linL linQ U */
static PyObject *orig(int i, PyObject *const *v, Py_ssize_t n) { if (!fb[i]) { PyErr_SetString(PyExc_RuntimeError, "no original function"); return NULL; } return PyObject_Vectorcall(fb[i], v, n, NULL); }

static inline int bl64(uint64_t x) { return x ? 64 - __builtin_clzll(x) : 0; }
static inline int bl128(u128 x) { uint64_t h = (uint64_t)(x >> 64); return h ? 64 + bl64(h) : bl64((uint64_t)x); }
static inline uint64_t ab(int64_t x) { return x < 0 ? 0 - (uint64_t)x : (uint64_t)x; }

/* 1 = read, 0 = does not fit, -1 = Python error */
static int rd_list(PyObject *g, PyObject *name, int64_t *v) {
    PyObject *l = PyObject_GetAttr(g, name);
    if (!l) return -1;
    if (!PyList_CheckExact(l) || PyList_GET_SIZE(l) != 10) { Py_DECREF(l); return 0; }
    for (int i = 0; i < 10; i++) {
        PyObject *x = PyList_GET_ITEM(l, i); int ov = 0;
        if (!PyLong_Check(x)) { Py_DECREF(l); return 0; }
        long long y = PyLong_AsLongLongAndOverflow(x, &ov);
        if (ov || y == INT64_MIN) { Py_DECREF(l); return 0; }
        v[i] = y;
    }
    Py_DECREF(l); return 1;
}

static int rd(PyObject *g, G *t) {
    int k = rd_list(g, s_a, t->a); if (k != 1) return k;
    k = rd_list(g, s_b, t->b); if (k != 1) return k;
    PyObject *r = PyObject_GetAttr(g, s_r); if (!r) return -1;
    int ov = 0; long long y = PyLong_Check(r) ? PyLong_AsLongLongAndOverflow(r, &ov) : -1; int big = !PyLong_Check(r); Py_DECREF(r);
    if (big || ov || y < 0) { if (PyErr_Occurred()) PyErr_Clear(); return 0; }
    t->r = (uint64_t)y;
    PyObject *o = PyObject_GetAttr(g, s_o); if (!o) return -1;
    y = PyLong_Check(o) ? PyLong_AsLongLongAndOverflow(o, &ov) : 0; big = !PyLong_Check(o); Py_DECREF(o);
    if (big || ov || y > 1000000 || y < -1000000) return 0;
    t->o = (long)y; return 1;
}

static PyObject *big(const void *p, size_t n, int sgn) {
    return PyLong_FromNativeBytes(p, n, Py_ASNATIVEBYTES_LITTLE_ENDIAN | (sgn ? 0 : Py_ASNATIVEBYTES_UNSIGNED_BUFFER));
}
static inline PyObject *l128(i128 x) { return (x >= INT64_MIN && x <= INT64_MAX) ? PyLong_FromLongLong((long long)x) : big(&x, 16, 1); }
static inline PyObject *l512(i512 x) { if (x >= INT64_MIN && x <= INT64_MAX) return PyLong_FromLongLong((long long)x); unsigned char c[64]; memcpy(c, &x, 64); return big(c, 64, 1); }
static inline PyObject *l256(i256 x) { if (x >= INT64_MIN && x <= INT64_MAX) return PyLong_FromLongLong((long long)x); unsigned char c[32]; memcpy(c, &x, 32); return big(c, 32, 1); }

/* a new GQ from two ready lists and r (all references stolen); __init__ is not run, its two list copies are not needed */
static PyObject *mk(long o, PyObject *a, PyObject *b, PyObject *r) {
    PyObject *x = NULL, *po = PyLong_FromLong(o);
    if (a && b && r && po && (x = ((PyTypeObject *)GQcls)->tp_new((PyTypeObject *)GQcls, noargs, NULL)))
        if (PyObject_SetAttr(x, s_o, po) || PyObject_SetAttr(x, s_a, a) || PyObject_SetAttr(x, s_b, b) || PyObject_SetAttr(x, s_r, r)) Py_CLEAR(x);
    Py_XDECREF(po); Py_XDECREF(a); Py_XDECREF(b); Py_XDECREF(r); return x;
}

/* ---- OMGT.GDiscV1: up, low */
static inline u128 nstep(u128 n, u128 x) { return (x + (x ? n / x : 0)) / 2 + 1; }
static inline u128 up(int64_t a, int64_t b) {
    u128 n = (u128)((i128)a * a) + (u128)((i128)b * b); int l = n ? bl128(n) - 1 : 0; u128 r = nstep(n, nstep(n, nstep(n, (u128)1 << (l / 2 + 1))));
    return n <= r * r ? r : (u128)ab(a) + ab(b);
}
static inline u128 low(int64_t a, int64_t b) { u128 u = up(a, b), n = (u128)((i128)a * a) + (u128)((i128)b * b); return u ? n / u : 0; }

static void norms(const G *g, u128 *L, u128 *Q, u128 *U) {
    *L = *Q = 0; for (int k = 1; k < 4; k++) *L += up(g->a[k], g->b[k]); for (int k = 4; k < 10; k++) *Q += up(g->a[k], g->b[k]);
    *U = up(g->a[0], g->b[0]) + *L + *Q;
}

static const signed char PR[10][5][2] = {{{0,0},{-1}}, {{0,1},{1,0},{-1}}, {{0,2},{2,0},{-1}}, {{0,3},{3,0},{-1}}, {{0,4},{4,0},{1,1},{-1}}, {{0,5},{5,0},{1,2},{2,1},{-1}},
    {{0,6},{6,0},{1,3},{3,1},{-1}}, {{0,7},{7,0},{2,2},{-1}}, {{0,8},{8,0},{2,3},{3,2},{-1}}, {{0,9},{9,0},{3,3},{-1}}};

static PyObject *f_mul(PyObject *self, PyObject *const *v, Py_ssize_t n) {
    G g, h; if (n != 2) { PyErr_SetString(PyExc_TypeError, "mul(g, h)"); return NULL; }
    int k = rd(v[0], &g); if (k == 1) k = rd(v[1], &h); if (k < 0) return NULL; if (!k) return orig(0, v, 2);
    uint64_t mg = 0, mh = 0; for (int i = 0; i < 10; i++) { mg |= ab(g.a[i]) | ab(g.b[i]); mh |= ab(h.a[i]) | ab(h.b[i]); }
    PyObject *A = PyList_New(10), *B = PyList_New(10); if (!A || !B) { Py_XDECREF(A); Py_XDECREF(B); return NULL; }
    if (bl64(mg) + bl64(mh) <= 123) {          /* at most 4 pairs of 2 products below 2^123: the sum stays below 2^126 */
        for (int c = 0; c < 10; c++) {
            i128 x = 0, y = 0;
            for (const signed char (*p)[2] = PR[c]; (*p)[0] >= 0; p++) { int i = (*p)[0], j = (*p)[1]; x += (i128)g.a[i] * h.a[j] - (i128)g.b[i] * h.b[j]; y += (i128)g.a[i] * h.b[j] + (i128)g.b[i] * h.a[j]; }
            PyList_SET_ITEM(A, c, l128(x >> 60)); PyList_SET_ITEM(B, c, l128(y >> 60));
        }
    } else
        for (int c = 0; c < 10; c++) {
            i256 x = 0, y = 0;
            for (const signed char (*p)[2] = PR[c]; (*p)[0] >= 0; p++) { int i = (*p)[0], j = (*p)[1]; x += (i256)((i128)g.a[i] * h.a[j]) - (i256)((i128)g.b[i] * h.b[j]); y += (i256)((i128)g.a[i] * h.b[j]) + (i256)((i128)g.b[i] * h.a[j]); }
            PyList_SET_ITEM(A, c, l256(x >> 60)); PyList_SET_ITEM(B, c, l256(y >> 60));
        }
    u128 gL, gQ, gU, hL, hQ, hU; norms(&g, &gL, &gQ, &gU); norms(&h, &hL, &hQ, &hU);
    int bg = bl128(gU | g.r), bh = bl128(hU | h.r); PyObject *R;
    if (bg + bh <= 124) R = l128((i128)((gU * h.r + hU * g.r + (u128)g.r * h.r + gL * hQ + gQ * hL + gQ * hQ) >> 60) + 21);
    else R = l256((i256)(((u256)gU * h.r + (u256)hU * g.r + (u256)g.r * h.r + (u256)gL * hQ + (u256)gQ * hL + (u256)gQ * hQ) >> 60) + 21);
    return mk(g.o + h.o, A, B, R);
}

static inline i512 flq(i512 x, i512 y) { if (!y) return 0; i512 q = x / y; if (x < 0 && q * y != x) q -= 1; return q; }   /* Python's //, 0 for y = 0 */
static const signed char QT[10][3] = {{0}, {0}, {0}, {0}, {1,1,1}, {2,1,2}, {2,1,3}, {1,2,2}, {2,2,3}, {1,3,3}};

static PyObject *f_inv(PyObject *self, PyObject *x) {
    G g; int k = rd(x, &g); if (k < 0) return NULL; if (!k) return orig(1, &x, 1);
    const i512 D = (i512)1 << 60, DD = (i512)1 << 120; i512 a0 = g.a[0], b0 = g.b[0], n = a0 * a0 + b0 * b0, pp = a0 * a0 - b0 * b0, qq = -2 * a0 * b0;
    i512 p3r = a0 * a0 * a0 - 3 * a0 * b0 * b0, p3i = b0 * b0 * b0 - 3 * a0 * a0 * b0, n2 = n * n, n3 = n2 * n; (void)D;
    PyObject *A = PyList_New(10), *B = PyList_New(10); if (!A || !B) { Py_XDECREF(A); Py_XDECREF(B); return NULL; }
    PyList_SET_ITEM(A, 0, l512(flq(a0 * DD, n))); PyList_SET_ITEM(B, 0, l512(flq(-b0 * DD, n)));
    for (int c = 1; c < 4; c++) {
        i512 a = g.a[c], b = g.b[c];
        PyList_SET_ITEM(A, c, l512(flq(-DD * (a * pp - b * qq), n2))); PyList_SET_ITEM(B, c, l512(flq(-DD * (a * qq + b * pp), n2)));
    }
    for (int c = 4; c < 10; c++) {
        int f = QT[c][0], i = QT[c][1], j = QT[c][2]; i512 ai = g.a[i], bi = g.b[i], aj = g.a[j], bj = g.b[j], ak = g.a[c], bk = g.b[c], cr = ai * aj - bi * bj, ci = ai * bj + bi * aj;
        PyList_SET_ITEM(A, c, l512(flq(DD * (f * (cr * p3r - ci * p3i) - n * (ak * pp - bk * qq)), n3)));
        PyList_SET_ITEM(B, c, l512(flq(DD * (f * (cr * p3i + ci * p3r) - n * (ak * qq + bk * pp)), n3)));
    }
    u128 L_, Q_, U_; norms(&g, &L_, &Q_, &U_); i512 lo = (i512)low(g.a[0], g.b[0]), L = (i512)L_, Q = (i512)Q_, r = (i512)g.r, m = lo > L ? lo - L : 0; m = m > Q ? m - Q : 0; m = m > r ? m - r : 0;
    i512 s = L + Q + r, num = DD * (r * lo * m + (Q + r) * (2 * L + Q + r) * m + s * s * s);
    return mk(-g.o, A, B, l512(flq(num, lo * lo * lo * m) + 21));
}

static PyObject *f_addE(PyObject *self, PyObject *const *v, Py_ssize_t n) {
    G g, h; if (n != 2) { PyErr_SetString(PyExc_TypeError, "addE(g, h)"); return NULL; }
    int k = rd(v[0], &g); if (k == 1) k = rd(v[1], &h); if (k < 0) return NULL; if (!k) return orig(2, v, 2);
    PyObject *A = PyList_New(10), *B = PyList_New(10); if (!A || !B) { Py_XDECREF(A); Py_XDECREF(B); return NULL; }
    for (int i = 0; i < 10; i++) { PyList_SET_ITEM(A, i, l128((i128)g.a[i] + h.a[i])); PyList_SET_ITEM(B, i, l128((i128)g.b[i] + h.b[i])); }
    return mk(g.o, A, B, l128((i128)g.r + h.r));
}

static PyObject *f_neg(PyObject *self, PyObject *x) {
    G g; int k = rd(x, &g); if (k < 0) return NULL; if (!k) return orig(3, &x, 1);
    PyObject *A = PyList_New(10), *B = PyList_New(10); if (!A || !B) { Py_XDECREF(A); Py_XDECREF(B); return NULL; }
    for (int i = 0; i < 10; i++) { PyList_SET_ITEM(A, i, PyLong_FromLongLong(-g.a[i])); PyList_SET_ITEM(B, i, PyLong_FromLongLong(-g.b[i])); }
    return mk(g.o, A, B, PyLong_FromUnsignedLongLong(g.r));
}

/* scal(lo, hi, g) with lo = l * D // 2^30, hi = h * D // 2^30 + 1 made by the wrapper: coefficients x (lo + hi) // 2^61, radius (2 hi r + max(0, hi - lo) U) // 2^61 + 21, order 0 */
static PyObject *f_scal(PyObject *self, PyObject *const *v, Py_ssize_t n) {
    G g; if (n != 3) { PyErr_SetString(PyExc_TypeError, "scal(lo, hi, g)"); return NULL; }
    int o1 = 0, o2 = 0; long long lo = PyLong_AsLongLongAndOverflow(v[0], &o1), hi = PyLong_AsLongLongAndOverflow(v[1], &o2);
    if (PyErr_Occurred()) return NULL;
    if (o1 || o2 || lo < 0 || hi < 0) return orig(4, v, 3);
    int k = rd(v[2], &g); if (k < 0) return NULL; if (!k) return orig(4, v, 3);
    i256 m = (i256)lo + hi; PyObject *A = PyList_New(10), *B = PyList_New(10); if (!A || !B) { Py_XDECREF(A); Py_XDECREF(B); return NULL; }
    for (int i = 0; i < 10; i++) { PyList_SET_ITEM(A, i, l256((i256)g.a[i] * m >> 61)); PyList_SET_ITEM(B, i, l256((i256)g.b[i] * m >> 61)); }
    u128 L, Q, U; norms(&g, &L, &Q, &U);
    return mk(0, A, B, l256((i256)(((u256)2 * (u256)hi * g.r + (u256)(hi > lo ? hi - lo : 0) * U) >> 61) + 21));
}

static PyObject *nrm(PyObject *x, int w) {
    G g; int k = rd(x, &g); if (k < 0) return NULL; if (!k) return orig(5 + w, &x, 1);
    u128 L, Q, U; norms(&g, &L, &Q, &U); return l128((i128)(w == 0 ? L : w == 1 ? Q : U));
}
static PyObject *f_linL(PyObject *self, PyObject *x) { return nrm(x, 0); }
static PyObject *f_linQ(PyObject *self, PyObject *x) { return nrm(x, 1); }
static PyObject *f_U(PyObject *self, PyObject *x) { return nrm(x, 2); }

static PyObject *f_set(PyObject *self, PyObject *c) { if (!PyType_Check(c)) { PyErr_SetString(PyExc_TypeError, "class"); return NULL; } Py_XDECREF(GQcls); Py_INCREF(c); GQcls = c; Py_RETURN_NONE; }

static PyObject *f_orig(PyObject *self, PyObject *const *v, Py_ssize_t n) { if (n != 8) { PyErr_SetString(PyExc_TypeError, "8 functions"); return NULL; } for (int i = 0; i < 8; i++) { Py_XDECREF(fb[i]); Py_INCREF(v[i]); fb[i] = v[i]; } Py_RETURN_NONE; }
static PyObject *f_method(PyObject *self, PyObject *f) { return PyInstanceMethod_New(f); }
static PyMethodDef M_[] = {{"mul", (PyCFunction)(void (*)(void))f_mul, METH_FASTCALL, ""}, {"inv", f_inv, METH_O, ""}, {"addE", (PyCFunction)(void (*)(void))f_addE, METH_FASTCALL, ""}, {"neg", f_neg, METH_O, ""},
    {"scal", (PyCFunction)(void (*)(void))f_scal, METH_FASTCALL, ""}, {"linL", f_linL, METH_O, ""}, {"linQ", f_linQ, METH_O, ""}, {"U", f_U, METH_O, ""}, {"set_class", f_set, METH_O, ""}, {"set_orig", (PyCFunction)(void (*)(void))f_orig, METH_FASTCALL, ""}, {"method", f_method, METH_O, ""}, {NULL, NULL, 0, NULL}};
static struct PyModuleDef D_ = {PyModuleDef_HEAD_INIT, "xgfast", NULL, -1, M_};
PyMODINIT_FUNC PyInit_xgfast(void) {
    s_o = PyUnicode_InternFromString("o"); s_a = PyUnicode_InternFromString("a"); s_b = PyUnicode_InternFromString("b"); s_r = PyUnicode_InternFromString("r"); noargs = PyTuple_New(0);
    return PyModule_Create(&D_);
}
