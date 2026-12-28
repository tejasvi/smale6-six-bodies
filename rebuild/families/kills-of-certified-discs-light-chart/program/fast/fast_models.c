/* NOTICE.  This file was written for these texts, but products, quotients, powers or absolute values of complex numbers, or sums, stand in it in the order in which NumPy takes them for arrays
   (https://github.com/numpy/numpy; numpy/_core/src/umath, loops and pairwise sum; numpy/_core/src/npymath, npy_math_complex), so that the last digits are the same.
   Changed: one number at a time, without the cases of infinite numbers.  The notice of NumPy:

   Copyright (c) 2005-2025, NumPy Developers.
   All rights reserved.

   Redistribution and use in source and binary forms, with or without
   modification, are permitted provided that the following conditions are
   met:

       * Redistributions of source code must retain the above copyright
          notice, this list of conditions and the following disclaimer.

       * Redistributions in binary form must reproduce the above
          copyright notice, this list of conditions and the following
          disclaimer in the documentation and/or other materials provided
          with the distribution.

       * Neither the name of the NumPy Developers nor the names of any
          contributors may be used to endorse or promote products derived
          from this software without specific prior written permission.

   THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
   "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
   LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
   A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
   OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
   SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
   LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
   DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
   THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
   (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
   OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE. */
/* fast_models.c: the product of two models (class KM of kitm_v5.py) in C, the same operations in the same order, so the same bits as with numpy:
   the complex product with one fused step for each part, the sums by degree with the matrix product of the library that numpy uses, the other sums in numpy's order (eight at a time).
   Build:  gcc -O2 -mavx2 -mfma -ffp-contract=off -shared -fPIC $(python3-config --includes) -o fast_models.abi3.so fast_models.c */
#define PY_SSIZE_T_CLEAN
#define Py_LIMITED_API 0x030b0000
#include <Python.h>
#include <stdint.h>
#include <string.h>
typedef void (*gemv_t)(int, int, int64_t, int64_t, double, const double *, int64_t, const double *, int64_t, double, double *, int64_t);
static gemv_t gemv = 0; static int N = 0, D = 0, NP = 0; static int PI_[4096], PJ_[4096], PK_[4096]; static double DG[16 * 256] __attribute__((aligned(64)));
/* numpy's sum of up to 128 numbers */
static double total(const double *a, int n) {
  if (n < 8) { double r = -0.0; for (int i = 0; i < n; i++) r += a[i]; return r; }
  double r[8]; int i; for (i = 0; i < 8; i++) r[i] = a[i];
  for (i = 8; i < n - (n % 8); i += 8) for (int j = 0; j < 8; j++) r[j] += a[i + j];
  double s = ((r[0] + r[1]) + (r[2] + r[3])) + ((r[4] + r[5]) + (r[6] + r[7])); for (; i < n; i++) s += a[i]; return s;
}
/* numpy's sum of any number of numbers: halves (a multiple of eight in the first one) down to 128 */
static double long_total(const double *a, int n) { if (n <= 128) return total(a, n); int m = n / 2; m -= m % 8; double x = long_total(a, m); return x + long_total(a + m, n - m); }
static int get(PyObject *o, Py_buffer *b, int flags, Py_ssize_t bytes) {
  if (PyObject_GetBuffer(o, b, flags) < 0) return -1;
  if (b->len != bytes) { PyBuffer_Release(b); PyErr_Format(PyExc_ValueError, "an array of %zd bytes was expected, not %zd", bytes, b->len); return -1; }
  return 0;
}
static PyObject *setup(PyObject *self, PyObject *args) { /* PI, PJ, PK (int64), the matrix of the degrees, address of cblas_dgemv (64 bit) */
  PyObject *a[4]; unsigned long long f; Py_buffer b[4]; int n, d; if (!PyArg_ParseTuple(args, "OOOOiiK", &a[0], &a[1], &a[2], &a[3], &n, &d, &f)) return 0;
  if (n > 256 || d + 1 > 16) { PyErr_SetString(PyExc_ValueError, "too many monomials"); return 0; }
  if (PyObject_GetBuffer(a[0], &b[0], PyBUF_C_CONTIGUOUS) < 0) return 0; int np = (int)(b[0].len / 8); if (np > 4096) { PyBuffer_Release(&b[0]); PyErr_SetString(PyExc_ValueError, "too many pairs"); return 0; }
  if (get(a[1], &b[1], PyBUF_C_CONTIGUOUS, np * 8) < 0) { PyBuffer_Release(&b[0]); return 0; }
  if (get(a[2], &b[2], PyBUF_C_CONTIGUOUS, np * 8) < 0) { PyBuffer_Release(&b[0]); PyBuffer_Release(&b[1]); return 0; }
  if (get(a[3], &b[3], PyBUF_C_CONTIGUOUS, (Py_ssize_t)n * (d + 1) * 8) < 0) { PyBuffer_Release(&b[0]); PyBuffer_Release(&b[1]); PyBuffer_Release(&b[2]); return 0; }
  for (int k = 0; k < np; k++) { PI_[k] = (int)((int64_t *)b[0].buf)[k]; PJ_[k] = (int)((int64_t *)b[1].buf)[k]; PK_[k] = (int)((int64_t *)b[2].buf)[k]; }
  memcpy(DG, b[3].buf, (size_t)n * (d + 1) * 8); for (int i = 0; i < 4; i++) PyBuffer_Release(&b[i]); N = n; D = d; NP = np; gemv = (gemv_t)(uintptr_t)f; Py_RETURN_NONE;
}
static PyObject *norms(PyObject *self, PyObject *const *a, Py_ssize_t na) { /* c, out: the sums of |real| and of |imaginary| parts by degree, one behind the other */
  Py_buffer c, o; if (na != 2) { PyErr_SetString(PyExc_TypeError, "c, out"); return 0; } if (get(a[0], &c, PyBUF_C_CONTIGUOUS, N * 16) < 0) return 0; if (get(a[1], &o, PyBUF_C_CONTIGUOUS | PyBUF_WRITABLE, (D + 1) * 16) < 0) { PyBuffer_Release(&c); return 0; }
  double v[256] __attribute__((aligned(64))), w[256] __attribute__((aligned(64))); const double *z = c.buf; double *r = o.buf; for (int i = 0; i < N; i++) { v[i] = __builtin_fabs(z[2 * i]); w[i] = __builtin_fabs(z[2 * i + 1]); }
  gemv(102, 112, N, D + 1, 1., DG, N, v, 1, 0., r, 1); gemv(102, 112, N, D + 1, 1., DG, N, w, 1, 0., r + D + 1, 1); PyBuffer_Release(&c); PyBuffer_Release(&o); Py_RETURN_NONE;
}
static double cross(const double *x, const double *t) { double w[16]; for (int j = 1; j <= D; j++) w[j - 1] = x[j] * t[D + 1 - j]; return total(w, D); }
static PyObject *mul(PyObject *self, PyObject *const *a, Py_ssize_t na_) { /* c1, c2, norms1, norms2, er1, ei1, er2, ei2, out  ->  (er, ei) */
  if (na_ != 9) { PyErr_SetString(PyExc_TypeError, "nine arguments"); return 0; }
  double se = PyFloat_AsDouble(a[4]), si = PyFloat_AsDouble(a[5]), oe = PyFloat_AsDouble(a[6]), oi = PyFloat_AsDouble(a[7]); if (PyErr_Occurred()) return 0;
  Py_buffer b[5]; Py_ssize_t len[5] = {N * 16, N * 16, (D + 1) * 16, (D + 1) * 16, N * 16}; PyObject *q[5] = {a[0], a[1], a[2], a[3], a[8]};
  for (int i = 0; i < 5; i++) if (get(q[i], &b[i], i == 4 ? PyBUF_C_CONTIGUOUS | PyBUF_WRITABLE : PyBUF_C_CONTIGUOUS, len[i]) < 0) { while (i--) PyBuffer_Release(&b[i]); return 0; }
  const double *x = b[0].buf, *y = b[1].buf; double re[256], im[256]; memset(re, 0, N * 8); memset(im, 0, N * 8);
  for (int k = 0; k < NP; k++) { const double *u = x + 2 * PI_[k], *v = y + 2 * PJ_[k]; double wr = __builtin_fma(u[0], v[0], -(u[1] * v[1])), wi = __builtin_fma(u[0], v[1], u[1] * v[0]); re[PK_[k]] += wr; im[PK_[k]] += wi; }
  double *o = b[4].buf; for (int i = 0; i < N; i++) { o[2 * i] = re[i]; o[2 * i + 1] = im[i]; }
  const double *A = b[2].buf, *B = A + D + 1, *P = b[3].buf, *Q = P + D + 1; double na = total(A, D + 1), nb = total(B, D + 1), nc = total(P, D + 1), nd = total(Q, D + 1), tp[16], tq[16];
  tp[D] = P[D]; tq[D] = Q[D]; for (int j = D - 1; j >= 0; j--) { tp[j] = tp[j + 1] + P[j]; tq[j] = tq[j + 1] + Q[j]; }
  double er = na * oe + nc * se + nb * oi + nd * si + se * oe + si * oi + cross(A, tp) + cross(B, tq), ei = na * oi + nd * se + nb * oe + nc * si + se * oi + si * oe + cross(A, tq) + cross(B, tp);
  for (int i = 0; i < 5; i++) PyBuffer_Release(&b[i]); return Py_BuildValue("dd", er, ei);
}
static PyObject *mul_l1(PyObject *self, PyObject *const *a, Py_ssize_t na_) { /* c1, c2, |c1|, |c2|, out  ->  (sum of |c1|, sum of |c2|, sum of the products that are kept) : class TM of tm_v2.py */
  if (na_ != 5) { PyErr_SetString(PyExc_TypeError, "five arguments"); return 0; }
  Py_buffer b[5]; Py_ssize_t len[5] = {N * 16, N * 16, N * 8, N * 8, N * 16}; for (int i = 0; i < 5; i++) if (get(a[i], &b[i], i == 4 ? PyBUF_C_CONTIGUOUS | PyBUF_WRITABLE : PyBUF_C_CONTIGUOUS, len[i]) < 0) { while (i--) PyBuffer_Release(&b[i]); return 0; }
  const double *x = b[0].buf, *y = b[1].buf, *p = b[2].buf, *q = b[3].buf; double re[256], im[256]; static double w[4096]; memset(re, 0, N * 8); memset(im, 0, N * 8);
  for (int k = 0; k < NP; k++) { const double *u = x + 2 * PI_[k], *v = y + 2 * PJ_[k]; double wr = __builtin_fma(u[0], v[0], -(u[1] * v[1])), wi = __builtin_fma(u[0], v[1], u[1] * v[0]); re[PK_[k]] += wr; im[PK_[k]] += wi; w[k] = p[PI_[k]] * q[PJ_[k]]; }
  double *o = b[4].buf; for (int i = 0; i < N; i++) { o[2 * i] = re[i]; o[2 * i + 1] = im[i]; }
  double la = long_total(p, N), lb = long_total(q, N), t = long_total(w, NP); for (int i = 0; i < 5; i++) PyBuffer_Release(&b[i]); return Py_BuildValue("ddd", la, lb, t);
}
static PyMethodDef M[] = {{"mul_l1", (PyCFunction)(void (*)(void))mul_l1, METH_FASTCALL, 0}, {"setup", setup, METH_VARARGS, 0}, {"norms", (PyCFunction)(void (*)(void))norms, METH_FASTCALL, 0}, {"mul", (PyCFunction)(void (*)(void))mul, METH_FASTCALL, 0}, {0, 0, 0, 0}};
static struct PyModuleDef mod = {PyModuleDef_HEAD_INIT, "fast_models", "products of models, the same bits as with numpy", -1, M};
PyMODINIT_FUNC PyInit_fast_models(void) { return PyModule_Create(&mod); }
