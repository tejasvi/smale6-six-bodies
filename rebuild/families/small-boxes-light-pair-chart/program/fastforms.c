/* fastforms.c: the integer operations on affine forms (a, b, a0, b0, a1, b1, a2, b2, r) at scale 2^40 that the search for the leaves uses most, with 128 bit products.  The same integers as the Python functions of the same names;
   whenever a number leaves the safe range (2^63, products 2^120) the function answers None and the Python function does the work.  Optional: without this file everything runs in Python, some four times slower. */
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <limits.h>
typedef __int128 I; typedef long long L; typedef struct { L v[9]; } F;
#define LIM ((I)1 << 63)
#define SH 40
static inline I ab(I x) { return x < 0 ? -x : x; }
static inline I up2(I a, I b) { a = ab(a); b = ab(b); I m = a > b ? a + b / 2 + 1 : b + a / 2 + 1, n = a * a + b * b; I q = (n >> 64) == 0 && (m >> 64) == 0 ? (I)((unsigned long long)n / (unsigned long long)m) : n / m; return (m + q) / 2 + 1; }
static int get(PyObject *t, F *f) { if (!PyTuple_CheckExact(t) || PyTuple_GET_SIZE(t) != 9) return 0; for (int i = 0; i < 9; i++) { int o; L x = PyLong_AsLongLongAndOverflow(PyTuple_GET_ITEM(t, i), &o); if (o || x == LLONG_MIN) return 0; f->v[i] = x; } return 1; }
#if PY_VERSION_HEX >= 0x030D0000
#define wide(p) PyLong_FromNativeBytes(p, 16, -1)
#else
#define wide(p) _PyLong_FromByteArray((const unsigned char *)(p), 16, 1, 1)
#endif
static PyObject *num(I x) { return x >= -((I)1 << 62) && x < ((I)1 << 62) ? PyLong_FromLongLong((L)x) : wide(&x); }
static PyObject *put9(const I *x) { PyObject *t = PyTuple_New(9); if (!t) return 0; for (int i = 0; i < 9; i++) { PyObject *o = num(x[i]); if (!o) { Py_DECREF(t); return 0; } PyTuple_SET_ITEM(t, i, o); } return t; }
static inline I lin(const F *x) { return up2(x->v[2], x->v[3]) + up2(x->v[4], x->v[5]) + up2(x->v[6], x->v[7]); }
static inline unsigned long long big(const F *x) { unsigned long long m = 0; for (int i = 0; i < 9; i++) { unsigned long long q = x->v[i] < 0 ? -(unsigned long long)x->v[i] : (unsigned long long)x->v[i]; if (q > m) m = q; } return m; }
/* all sums below stay under 64 times the product of the two largest numbers */
static int mul_(const F *x, const F *y, I *o) { if ((unsigned __int128)big(x) * big(y) >= (unsigned __int128)1 << 120) return 0; const L *p = x->v, *q = y->v; I a = p[0], b = p[1], c = q[0], d = q[1], lx = lin(x), ly = lin(y), r = p[8], s = q[8]; o[0] = (a * c - b * d) >> SH; o[1] = (a * d + b * c) >> SH;
  for (int i = 2; i < 8; i += 2) { I a0 = p[i], b0 = p[i + 1], c0 = q[i], d0 = q[i + 1]; o[i] = (a * c0 - b * d0 + c * a0 - d * b0) >> SH; o[i + 1] = (a * d0 + b * c0 + c * b0 + d * a0) >> SH; }
  o[8] = ((lx * ly + (up2(a, b) + lx) * s + (up2(c, d) + ly) * r + r * s) >> SH) + 9; return 1; }
static inline I half(I x) { return x >> 1; }
#define TWO F x, y; if (n != 2) { PyErr_SetString(PyExc_TypeError, "two forms"); return 0; } if (!get(a[0], &x) || !get(a[1], &y)) Py_RETURN_NONE
#define ONE1 F x; if (n != 1) { PyErr_SetString(PyExc_TypeError, "one form"); return 0; } if (!get(a[0], &x)) Py_RETURN_NONE
static PyObject *f_mul(PyObject *m, PyObject *const *a, Py_ssize_t n) { TWO; I o[9]; if (!mul_(&x, &y, o)) Py_RETURN_NONE; return put9(o); }
static PyObject *f_add(PyObject *m, PyObject *const *a, Py_ssize_t n) { TWO; I o[9]; for (int i = 0; i < 9; i++) o[i] = (I)x.v[i] + y.v[i]; return put9(o); }
static PyObject *f_sub(PyObject *m, PyObject *const *a, Py_ssize_t n) { TWO; I o[9]; for (int i = 0; i < 8; i++) o[i] = (I)x.v[i] - y.v[i]; o[8] = (I)x.v[8] + y.v[8]; return put9(o); }
static PyObject *f_lin(PyObject *m, PyObject *const *a, Py_ssize_t n) { ONE1; return num(lin(&x)); }
static PyObject *f_szA(PyObject *m, PyObject *const *a, Py_ssize_t n) { ONE1; return num(up2(x.v[0], x.v[1]) + lin(&x) + x.v[8]); }
static PyObject *f_hiA(PyObject *m, PyObject *const *a, Py_ssize_t n) { ONE1; return num(up2(x.v[0], x.v[1]) + lin(&x)); }
static PyObject *f_up2(PyObject *m, PyObject *const *a, Py_ssize_t n) { int o, q; if (n != 2) { PyErr_SetString(PyExc_TypeError, "two numbers"); return 0; } L x = PyLong_AsLongLongAndOverflow(a[0], &o), y = PyLong_AsLongLongAndOverflow(a[1], &q); if (o || q || x == LLONG_MIN || y == LLONG_MIN) Py_RETURN_NONE; return num(up2(x, y)); }
/* prog(atoms, code): straight program over forms; atoms = list of tuples; code = bytes of (op, i, j): 0 add, 1 neg, 2 half, 3 three halves, 4 mul on the registers (atoms first); returns the list of all new registers or None */
static PyObject *f_prog(PyObject *m, PyObject *const *a, Py_ssize_t n) { if (n != 2 || !PyList_CheckExact(a[0]) || !PyBytes_CheckExact(a[1])) { PyErr_SetString(PyExc_TypeError, "prog(list, bytes)"); return 0; }
  static F R[1024]; int k = (int)PyList_GET_SIZE(a[0]); Py_ssize_t c = PyBytes_GET_SIZE(a[1]) / 6; const unsigned short *w = (const unsigned short *)PyBytes_AS_STRING(a[1]); if (k + c > 1024) Py_RETURN_NONE; for (int i = 0; i < k; i++) if (!get(PyList_GET_ITEM(a[0], i), &R[i])) Py_RETURN_NONE;
  PyObject *out = PyList_New(c); if (!out) return 0; for (Py_ssize_t t = 0; t < c; t++) { const F *x = &R[w[3 * t + 1]], *y = &R[w[3 * t + 2]]; I o[9]; switch (w[3 * t]) {
      case 0: for (int i = 0; i < 9; i++) o[i] = (I)x->v[i] + y->v[i]; break;
      case 1: for (int i = 0; i < 8; i++) o[i] = -(I)x->v[i]; o[8] = x->v[8]; break;
      case 2: for (int i = 0; i < 8; i++) o[i] = half(x->v[i]); o[8] = half(x->v[8]) + 5; break;
      case 3: for (int i = 0; i < 8; i++) o[i] = half((I)3 * x->v[i]); o[8] = half((I)3 * x->v[8]) + 5; break;
      default: if (!mul_(x, y, o)) { Py_DECREF(out); Py_RETURN_NONE; } }
    for (int i = 0; i < 9; i++) { if (o[i] >= LIM || o[i] <= -LIM) { Py_DECREF(out); Py_RETURN_NONE; } R[k + t].v[i] = (L)o[i]; } PyObject *z = put9(o); if (!z) { Py_DECREF(out); return 0; } PyList_SET_ITEM(out, t, z); } return out; }
/* fill(M, buffer): the numbers of a matrix of forms as doubles / 2^40, buffer[9][rows][columns] */
static PyObject *f_fill(PyObject *m, PyObject *const *a, Py_ssize_t n) { Py_buffer b; if (n != 2 || !PyList_CheckExact(a[0]) || PyObject_GetBuffer(a[1], &b, PyBUF_WRITABLE)) return 0; double *d = b.buf; Py_ssize_t r = PyList_GET_SIZE(a[0]); int ok = 1; Py_ssize_t c = r ? PyList_GET_SIZE(PyList_GET_ITEM(a[0], 0)) : 0; if (b.len != (Py_ssize_t)(9 * r * c * sizeof(double))) ok = 0;
  for (Py_ssize_t i = 0; i < r && ok; i++) for (Py_ssize_t j = 0; j < c && ok; j++) { F x; if (!get(PyList_GET_ITEM(PyList_GET_ITEM(a[0], i), j), &x)) { ok = 0; break; } for (int k = 0; k < 9; k++) d[(k * r + i) * c + j] = (double)x.v[k]; } PyBuffer_Release(&b); if (ok) Py_RETURN_TRUE; Py_RETURN_NONE; }
static PyMethodDef M[] = {{"mul", (PyCFunction)f_mul, METH_FASTCALL, 0}, {"add", (PyCFunction)f_add, METH_FASTCALL, 0}, {"sub", (PyCFunction)f_sub, METH_FASTCALL, 0}, {"lin", (PyCFunction)f_lin, METH_FASTCALL, 0}, {"szA", (PyCFunction)f_szA, METH_FASTCALL, 0}, {"hiA", (PyCFunction)f_hiA, METH_FASTCALL, 0}, {"up2", (PyCFunction)f_up2, METH_FASTCALL, 0}, {"prog", (PyCFunction)f_prog, METH_FASTCALL, 0}, {"fill", (PyCFunction)f_fill, METH_FASTCALL, 0}, {0, 0, 0, 0}};
static struct PyModuleDef D = {PyModuleDef_HEAD_INIT, "fastforms", 0, -1, M, 0, 0, 0, 0};
PyMODINIT_FUNC PyInit_fastforms(void) { return PyModule_Create(&D); }
