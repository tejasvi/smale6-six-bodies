/* C = A B for a real matrix A (m x k) and a complex matrix B (k x n), stored by rows.  The sum over the inner index is taken in the pieces cut[0] .. cut[1] .. cut[nc - 1]: inside a piece one fused multiply-add after
   the other, then the pieces are added.  numpy's library does the same with pieces whose length hangs on the processor's cache; here the length is given.
   Origin: the order of the operations is that of two libraries, OpenBLAS 0.3.34 and numpy 2.5.3. Copyright (c) 2011-2014, The OpenBLAS Project; Copyright (c) 2005-2025, NumPy Developers.
   Both are under the BSD-3-Clause licence, whose texts stand once in the release. */
#include <math.h>
void product(int m, int k, int n, const double *A, const double *B, int nc, const int *cut, double *C)
{
    for (int i = 0; i < m; i++)
        for (int j = 0; j < n; j++) {
            double re = 0, im = 0;
            for (int p = 0; p + 1 < nc; p++) {
                double r = 0, s = 0;
                for (int t = cut[p]; t < cut[p + 1]; t++) {
                    const double a = A[(long)i * k + t], *b = B + 2 * ((long)t * n + j);
                    r = fma(a, b[0], r);
                    s = fma(a, b[1], s);
                }
                re = p ? re + r : r;
                im = p ? im + s : s;
            }
            C[2 * ((long)i * n + j)] = re;
            C[2 * ((long)i * n + j) + 1] = im;
        }
}
