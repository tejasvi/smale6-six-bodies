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
typedef struct { double r, i; } C;
static inline C neg(C a) { return (C){-a.r, -a.i}; }
static inline C mcc(C a, C b) { return (C){a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; }
static inline C mcr(C a, double b) { return (C){a.r * b, a.i * b}; }
static inline C mrc(double a, C b) { return (C){a * b.r, a * b.i}; }
static inline C pcc(C a, C b) { return (C){a.r + b.r, a.i + b.i}; }
static inline C pcr(C a, double b) { return (C){a.r + b, a.i}; }
static inline C prc(double a, C b) { return (C){a + b.r, b.i}; }
static inline C qcc(C a, C b) { return (C){a.r - b.r, a.i - b.i}; }
static inline C qcr(C a, double b) { return (C){a.r - b, a.i}; }
static inline C qrc(double a, C b) { return (C){a - b.r, -b.i}; }
/* powers of real numbers: always the function of the C library, also for squares, as numpy does it (a compiler would put a product in its place) */
static double (*volatile library_pow)(double, double) = pow;
static double whole(double x, int n) { return library_pow(x, n); }
/* whole powers of complex numbers as numpy forms them for a single number */
static C power(C a, int n)
{
    if (n == 1) return a;
    if (n == 2) return mcc(a, a);
    if (n == 3) return mcc(a, mcc(a, a));
    C r = {1, 0}, p = a;
    for (int m = 1;;) { if (n & m) r = mcc(r, p); m <<= 1; if (n < m) return r; p = mcc(p, p); }
}
