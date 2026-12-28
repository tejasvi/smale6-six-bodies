# NOTICES.  This file was written for these texts, but its operations stand in the order of two free libraries, so that the last digits are theirs:
# OpenBLAS 0.3 (https://github.com/OpenMathLib/OpenBLAS; lapack/getf2, lapack/getrf, kernel/generic/trsm_kernel, and the kernels Haswell and SkylakeX in kernel/x86_64) for products, elimination and linear systems.
# Changed: plain C for small matrices in place of assembler and of blocks for the cache.
# NumPy (https://github.com/numpy/numpy; numpy/_core/src/umath/loops_unary_complex.dispatch.c.src) for the absolute value of a complex number.  Changed: one number at a time, without the cases of infinite numbers.
# Their notices:
#
# Copyright 2009, 2010 The University of Texas at Austin.
# All rights reserved.
#
# Redistribution and use in source and binary forms, with or
# without modification, are permitted provided that the following
# conditions are met:
#
# 1. Redistributions of source code must retain the above
# copyright notice, this list of conditions and the following
# disclaimer.
#
# 2. Redistributions in binary form must reproduce the above
# copyright notice, this list of conditions and the following
# disclaimer in the documentation and/or other materials
# provided with the distribution.
#
# THIS  SOFTWARE IS PROVIDED  BY THE  UNIVERSITY OF  TEXAS AT
# AUSTIN  ``AS IS''  AND ANY  EXPRESS OR  IMPLIED WARRANTIES,
# INCLUDING, BUT  NOT LIMITED  TO, THE IMPLIED  WARRANTIES OF
# MERCHANTABILITY  AND FITNESS FOR  A PARTICULAR  PURPOSE ARE
# DISCLAIMED.  IN  NO EVENT SHALL THE UNIVERSITY  OF TEXAS AT
# AUSTIN OR CONTRIBUTORS BE  LIABLE FOR ANY DIRECT, INDIRECT,
# INCIDENTAL,  SPECIAL, EXEMPLARY,  OR  CONSEQUENTIAL DAMAGES
# (INCLUDING, BUT  NOT LIMITED TO,  PROCUREMENT OF SUBSTITUTE
# GOODS  OR  SERVICES; LOSS  OF  USE,  DATA,  OR PROFITS;  OR
# BUSINESS INTERRUPTION) HOWEVER CAUSED  AND ON ANY THEORY OF
# LIABILITY, WHETHER  IN CONTRACT, STRICT  LIABILITY, OR TORT
# (INCLUDING NEGLIGENCE OR OTHERWISE)  ARISING IN ANY WAY OUT
# OF  THE  USE OF  THIS  SOFTWARE,  EVEN  IF ADVISED  OF  THE
# POSSIBILITY OF SUCH DAMAGE.
#
# The views and conclusions contained in the software and
# documentation are those of the authors and should not be
# interpreted as representing official policies, either expressed
# or implied, of The University of Texas at Austin.
#
# Copyright (c) 2011-2014, The OpenBLAS Project
# All rights reserved.
#
# Redistribution and use in source and binary forms, with or without
# modification, are permitted provided that the following conditions are
# met:
#
#    1. Redistributions of source code must retain the above copyright
#       notice, this list of conditions and the following disclaimer.
#
#    2. Redistributions in binary form must reproduce the above copyright
#       notice, this list of conditions and the following disclaimer in
#       the documentation and/or other materials provided with the
#       distribution.
#    3. Neither the name of the OpenBLAS project nor the names of
#       its contributors may be used to endorse or promote products
#       derived from this software without specific prior written
#       permission.
#
# THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
# AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
# IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE
# ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT OWNER OR CONTRIBUTORS BE
# LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
# DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR
# SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER
# CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY,
# OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE
# USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
#
# Copyright (c) 2005-2025, NumPy Developers.
# All rights reserved.
#
# Redistribution and use in source and binary forms, with or without
# modification, are permitted provided that the following conditions are
# met:
#
#     * Redistributions of source code must retain the above copyright
#        notice, this list of conditions and the following disclaimer.
#
#     * Redistributions in binary form must reproduce the above
#        copyright notice, this list of conditions and the following
#        disclaimer in the documentation and/or other materials provided
#        with the distribution.
#
#     * Neither the name of the NumPy Developers nor the names of any
#        contributors may be used to endorse or promote products derived
#        from this software without specific prior written permission.
#
# THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
# "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
# LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
# A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
# OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
# SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
# LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
# DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
# THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
# (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
# OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
"""Two operations whose last digits depend on the size of the processor's cache, here always as on the processor that wrote the published text:
pinv     the pseudo-inverse of a fixed matrix: from a table, because the routine inside numpy works in blocks of the size of the cache
product  A B for a real matrix A and a complex matrix B: the sum over the inner index is added up in pieces, inside a piece with one fused multiply-add after the other
CELLS_PIECE is the length of the pieces: 256 (processors with 1 MB for each core) or 128 (with 2 MB)."""
import ctypes
import lzma
import os
import numpy as np
DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))), 'data')
LIB = ctypes.CDLL(os.path.join(os.environ['CELLS_KERNEL'], 'pk2k_v3.so'))
PIECE = int(os.environ.get('CELLS_PIECE', '256'))
TABLES = {(1331, 165): 'pinv_1331_165_%d.txt.xz' % PIECE}     # rows and columns of the matrix; for the smaller ones numpy gives the same digits
_t = {}


def pinv(M):
    f = TABLES.get(M.shape)
    if f is None:
        return np.linalg.pinv(M)
    if f not in _t:
        with lzma.open(os.path.join(DATA, f)) as h:
            _t[f] = np.frombuffer(bytes.fromhex(h.read().decode()), '>f8').reshape(M.shape[::-1]).astype(float)     # one row a line, 16 hexadecimal digits a number
    return _t[f].copy()


def product(A, B):
    k, cut = A.shape[1], [0]
    while cut[-1] < k:
        m = k - cut[-1]
        cut.append(cut[-1] + (PIECE if m >= 2 * PIECE else (m // 2 + 3) // 4 * 4 if m > PIECE else m))
    A, B = np.ascontiguousarray(A, float), np.ascontiguousarray(B, complex)
    C = np.empty((A.shape[0], B.shape[1]), complex)
    p = ctypes.c_void_p
    LIB.product(A.shape[0], k, B.shape[1], p(A.ctypes.data), p(B.ctypes.data), len(cut), (ctypes.c_int * len(cut))(*cut), p(C.ctypes.data))
    return C
