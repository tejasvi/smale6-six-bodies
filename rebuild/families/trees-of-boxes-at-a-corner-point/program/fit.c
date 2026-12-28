/* NOTICE.  This file was written for these texts, but the order of its operations is that of routines of LAPACK (https://github.com/Reference-LAPACK/lapack), so that the last digits are theirs.
   Changed: written in another language, for small matrices, without the guards against overflow.  The notice of LAPACK:

   Copyright (c) 1992-2023 The University of Tennessee and The University
                           of Tennessee Research Foundation.  All rights
                           reserved.
   Copyright (c) 2000-2023 The University of California Berkeley. All
                           rights reserved.
   Copyright (c) 2006-2023 The University of Colorado Denver.  All rights
                           reserved.

   Redistribution and use in source and binary forms, with or without
   modification, are permitted provided that the following conditions are
   met:

   - Redistributions of source code must retain the above copyright
     notice, this list of conditions and the following disclaimer.

   - Redistributions in binary form must reproduce the above copyright
     notice, this list of conditions and the following disclaimer listed
     in this license in the documentation and/or other materials
     provided with the distribution.

   - Neither the name of the copyright holders nor the names of its
     contributors may be used to endorse or promote products derived from
     this software without specific prior written permission.

   The copyright holders provide no reassurances that the source code
   provided does not infringe any patent, copyright, or any other
   intellectual property rights of third parties.  The copyright holders
   disclaim any liability to any recipient for claims brought against
   recipient by any third party for infringement of that parties
   intellectual property rights.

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
/* fit.c: the quadratic polynomial 1, a, b, a a, a b, b b that fits nine values at a, b = -1, 0, 1 best, with the last digits of LAPACK's zgelsd */
#include <math.h>
#include "fit_constants.h"
/* reflection b -= tau v (v b), v[0] = 1, on m places with step 1 */
static void reflect(int m, const double *v, double tau, double *b)
{
    int last = m;
    if (tau == 0) return;
    while (last > 1 && v[last - 1] == 0) last--;
    if (last == 1) { b[0] *= 1 - tau; return; }
    const int n = last - 1, n4 = n - n % 4;
    double s[2] = {0, 0}, w = 0;
    for (int i = 0; i < n4; i++) s[i & 1] = fma(b[1 + i], v[1 + i], s[i & 1]);
    if (n4) w = s[0] + s[1];
    if (n > n4) { double t = b[1 + n4] * v[1 + n4]; for (int i = n4 + 1; i < n; i++) t += b[1 + i] * v[1 + i]; w += t; }
    w += b[0];
    b[0] -= tau * w;
    const double z = -tau * w;
    for (int i = 1; i <= n; i++) b[i] += z * v[i];
}
/* one real column of nine values; the six coefficients come first */
void fit(double *b)
{
    double c[6];
    for (int i = 0; i < 6; i++) reflect(9 - i, Q1[i], T1[i], b + i);
    for (int i = 0; i < 6; i++) reflect(6 - i, Q2[i], T2[i], b + i);
    for (int i = 0; i < 6; i++) { double s = 0; for (int k = 0; k < 6; k++) s = fma(UU[i][k], b[k], s); c[i] = s * (1. / DD[i]); }
    for (int i = 0; i < 6; i++) { double s = 0; for (int k = 0; k < 6; k++) s = fma(VV[i][k], c[k], s); b[i] = s * (1. / NORM); }
    for (int i = 4; i >= 0; i--) reflect(5 - i, P2[i], T3[i], b + 1 + i);
}
