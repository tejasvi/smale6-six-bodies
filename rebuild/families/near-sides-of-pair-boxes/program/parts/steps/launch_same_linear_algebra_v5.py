#!/usr/bin/env python3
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
"""launch_same_linear_algebra_v5.py FORM PROGRAM.py ARGS ..      runs a numpy program so that its linear algebra has the last digits of one kind of processor, whatever the processor is
FORM = avx512       OPENBLAS_CORETYPE=SkylakeX on AMD (long sums in pieces of 256)
       avx512intel  the same on Intel, or with OPENBLAS_L2_SIZE=2048 (pieces of 128)
       avx2         OPENBLAS_CORETYPE=Haswell, OPENBLAS_L2_SIZE=512 (pieces of 192)            SAME_PIECE=n takes another length
numpy 2.5.3 with its own OpenBLAS is the pattern. The program itself stays as it is; README.txt says what is replaced and what is not.
The C library's part (abs of ONE complex number, square roots of complex numbers, hypot) is not touched here: same_digits.c, laid before the C library with LD_PRELOAD, does that, also together with this file.
SAME_REPORT=1 prints at the end which calls were left to numpy: linear algebra that is not covered, and powers of real arrays (x ** y other than 0, 1, 2, -1, .5), which are different with and without AVX-512.
Compile fixed_linear_v5.c once:  cc -O2 -ffp-contract=off -shared -fPIC -o fixed_linear_v5.so fixed_linear_v5.c -lm   (beside this file, or SAME_LIB = its path)."""
import ast
import atexit
import collections
import ctypes
import importlib.abc
import importlib.util
import os
import subprocess
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
LIB = ctypes.CDLL(os.environ.get('SAME_LIB') or os.path.join(HERE, 'fixed_linear_v5.so'))
FORM = {'avx512': (0, 256), 'avx512intel': (0, 128), 'avx2': (1, 192)}
left, name, form, piece = collections.Counter(), 'avx512', 0, 256
own_solve, own_inv, own_matmul, own_dot = np.linalg.solve, np.linalg.inv, np.matmul, np.dot


def at(a):
    return ctypes.c_void_p(a.ctypes.data)


def solve(a, b, *more, **kw):
    A, B = np.asarray(a), np.asarray(b)
    one = B.ndim == 1
    n = A.shape[-1] if A.ndim else 0
    if not (more or kw) and A.ndim == B.ndim == 2 and 1 <= n <= 32 and A.shape[0] == n == B.shape[0] and B.shape[1] > 1 and 'c' in (A.dtype.kind, B.dtype.kind) and A.dtype.kind in 'fciu' and B.dtype.kind in 'fciu':     # several right sides
        A_, Y = np.ascontiguousarray(A, complex), np.array(B, complex, order='C')              # A_ needs a name: an array without one is gone before the call
        LIB.solve_many(n, Y.shape[1], at(A_), at(Y), form)
        return Y if np.all(np.isfinite(Y)) else own_solve(a, b)
    if more or kw or A.ndim < 2 or n < 1 or n > 32 or A.shape[-2] != n or not (one or B.shape[-1] == 1) or A.dtype.kind not in 'fciu' or B.dtype.kind not in 'fciu':
        left['solve', A.shape, B.shape, A.dtype.char] += 1
        return own_solve(a, b, *more, **kw)
    kind = complex if 'c' in (A.dtype.kind, B.dtype.kind) else float
    if kind is float and n > 24 and n % 2:
        left['solve', A.shape, B.shape, A.dtype.char] += 1
        return own_solve(a, b)
    if one:
        B = B[:, None]
    top = np.broadcast_shapes(A.shape[:-2], B.shape[:-2])
    A = np.ascontiguousarray(np.broadcast_to(A, top + (n, n)), kind)
    Y = np.array(np.broadcast_to(B, top + (n, 1)), kind, order='C')
    f, a_, y_ = (LIB.solve_one if kind is complex else LIB.solution), A.reshape(-1, n, n), Y.reshape(-1, n)
    for i in range(len(a_)):
        f(n, at(a_[i]), at(y_[i]), form)
    if not np.all(np.isfinite(Y)):                  # a singular matrix: numpy raises
        return own_solve(a, b)
    return Y[..., 0] if one else Y


def inv(a):
    A = np.asarray(a)
    n = A.shape[-1]
    if A.ndim < 2 or A.dtype.kind != 'c' or n > 32 or n < 1 or A.shape[-2] != n:
        left['inv', A.shape, A.dtype.char] += 1
        return own_inv(a)
    A = np.ascontiguousarray(A, complex)
    Y = np.empty_like(A)
    m = A.size // (n * n)
    if LIB.inverse(m, n, at(A), at(Y), form) or not np.all(np.isfinite(Y)):
        return own_inv(a)
    return Y


def lies(M):
    """how a matrix lies in memory: 'rows' one after the other, 'columns' (a transposed one), or 'loose'; numpy takes another way through the library for each when the other factor is a vector"""
    if M.dtype.char != 'D':                         # it is copied into complex numbers first
        return 'rows'
    s, t = M.strides[-2:]
    good = lambda s, t, n: t == 16 and s % 16 == 0 and s // 16 >= n
    return 'rows' if good(s, t, M.shape[-1]) else 'columns' if good(t, s, M.shape[-2]) else 'loose'


def matmul(a, b, *more, **kw):
    if more or kw or not (isinstance(a, np.ndarray) and isinstance(b, np.ndarray)) or a.ndim < 1 or b.ndim < 1 or 'c' not in (a.dtype.kind, b.dtype.kind) or a.dtype.kind == 'O' or b.dtype.kind == 'O':
        if isinstance(a, np.ndarray) and isinstance(b, np.ndarray):
            left['product', a.shape, b.shape, a.dtype.char + b.dtype.char] += 1
        return own_matmul(a, b, *more, **kw)
    A = a[None] if a.ndim == 1 else a
    B = b[:, None] if b.ndim == 1 else b
    n, k, m = A.shape[-2], A.shape[-1], B.shape[-1]
    both = a.dtype.kind == b.dtype.kind == 'c'
    matrices = n > 1 and m > 1
    if B.shape[-2] != k or min(n, k, m) < 1 or (matrices and both and max(n, m) > 40) or (not matrices and k > 256):
        left['product', a.shape, b.shape, a.dtype.char + b.dtype.char] += 1
        return own_matmul(a, b)
    top = np.broadcast_shapes(A.shape[:-2], B.shape[:-2])
    way = lies(b if n == 1 else a) if (n == 1) != (m == 1) and k > 1 else ''         # a matrix and a vector
    apart = way and (A if n == 1 else B).dtype.char == 'D' and (A.strides[-1] if n == 1 else B.strides[-2]) != 16     # the vector lies loosely
    loose = n == m == 1 and k > 1 and any(x.dtype.char == 'D' and x.strides[ax] != 16 for x, ax in ((A, -1), (B, -2)))     # vectors that do not lie densely in memory
    A = np.ascontiguousarray(np.broadcast_to(A, top + (n, k)), complex)
    B = np.ascontiguousarray(np.broadcast_to(B, top + (k, m)), complex)
    out = np.empty(top + (n, m), complex)
    a_, b_, o_ = A.reshape(-1, n, k), B.reshape(-1, k, m), out.reshape(-1, n, m)
    cut = [0]
    while cut[-1] < k:                              # a long sum of a product of two matrices is added up in pieces
        q = k - cut[-1]
        cut.append(k if not matrices or q <= piece else cut[-1] + (piece if q >= 2 * piece else (q // 2 + 3) // 4 * 4))
    for i in range(len(a_)):
        if loose:
            LIB.strided_dot(k, at(a_[i]), at(b_[i]), at(o_[i]), form)
        elif way == 'loose':
            LIB.plain_product(n, k, m, at(a_[i]), at(b_[i]), at(o_[i]))
        elif way:                                   # x @ B.T has the digits of B @ x, and A.T @ x those of x @ A
            turned = way == 'columns'
            x, y = (np.ascontiguousarray(b_[i].T), np.ascontiguousarray(a_[i].T)) if turned else (a_[i], b_[i])
            z, p, q = np.empty(n * m, complex), len(x), y.shape[1]
            if p == 1 and apart:
                LIB.loose_row(k, q, at(x), at(y), at(z), form)
            else:
                LIB.small_product(p, k, q, at(x), at(y), at(z), form)
            o_[i] = z.reshape(n, m)
        elif len(cut) == 2:
            LIB.small_product(n, k, m, at(a_[i]), at(b_[i]), at(o_[i]), form)
        else:
            part = np.empty((n, m), complex)
            for j, (s, e) in enumerate(zip(cut, cut[1:])):
                x, y = np.ascontiguousarray(a_[i][:, s:e]), b_[i][s:e]
                LIB.small_product(n, e - s, m, at(x), at(y), at(part), form)
                o_[i] = part if j == 0 else o_[i] + part
    if a.ndim == 1:
        out = out[..., 0, :]
    if b.ndim == 1:
        out = out[..., 0]
    return out[()] if out.ndim == 0 else out


def dot(a, b, *more, **kw):
    if not more and not kw and isinstance(a, np.ndarray) and isinstance(b, np.ndarray) and 1 <= a.ndim <= 2 and 1 <= b.ndim <= 2:
        return matmul(a, b)
    return own_dot(a, b, *more, **kw)


def inside_einsum(a, b, out=None, **kw):
    """the product that numpy's einsum(.., optimize=True) forms inside"""
    y = matmul(a, b, **kw)
    if out is None:
        return y
    out[...] = y
    return out


def any_power(a, b):
    """only counted, for the report: numpy itself takes the power"""
    if isinstance(a, np.ndarray) and a.ndim and a.dtype.kind == 'f' and not (np.ndim(b) == 0 and b in (0, 1, 2, -1, .5)):
        left['power of a real array', a.shape, b if np.ndim(b) == 0 else np.shape(b)] += 1
    return a ** b


def any_matmul(a, b):
    """the operator @ for whatever stands beside it"""
    return matmul(a, b) if isinstance(a, np.ndarray) and isinstance(b, np.ndarray) else a @ b


class Rewrite(ast.NodeTransformer):
    def visit_BinOp(self, node):
        self.generic_visit(node)
        if isinstance(node.op, ast.MatMult) or isinstance(node.op, ast.Pow) and os.environ.get('SAME_REPORT'):
            return ast.copy_location(ast.Call(ast.Name('_same_matmul' if isinstance(node.op, ast.MatMult) else '_same_power', ast.Load()), [node.left, node.right], []), node)
        return node

    def visit_AugAssign(self, node):
        self.generic_visit(node)
        if isinstance(node.op, ast.MatMult):
            left['the operator @='] += 1
        return node

    def visit_Call(self, node):
        self.generic_visit(node)
        if isinstance(node.func, ast.Attribute) and node.func.attr == 'dot' and len(node.args) == 1 and not node.keywords:
            return ast.copy_location(ast.Call(ast.Name('_same_dot', ast.Load()), [node.func.value, node.args[0]], []), node)
        return node


def method_dot(a, b):
    return dot(a, b) if isinstance(a, np.ndarray) else a.dot(b)


def code_of(path):
    with open(path, 'rb') as f:
        tree = Rewrite().visit(ast.parse(f.read(), path))
    return compile(ast.fix_missing_locations(tree), path, 'exec')


class Finder(importlib.abc.MetaPathFinder, importlib.abc.Loader):
    """modules out of the folders of the program, with their @ rewritten"""

    def __init__(self, folders):
        self.folders = folders

    def find_spec(self, name, path=None, target=None):
        for d in (path or self.folders + [p for p in sys.path if p and os.path.abspath(p) not in (HERE,) and 'site-packages' not in p and 'dist-packages' not in p and os.sep + 'python3' not in p]):
            p = os.path.join(d, name.split('.')[-1] + '.py')
            if os.path.isfile(p):
                return importlib.util.spec_from_file_location(name, p, loader=self)
        return None

    def create_module(self, spec):
        return None

    def exec_module(self, module):
        module.__dict__.update(_same_matmul=any_matmul, _same_dot=method_dot, _same_power=any_power)
        exec(code_of(module.__spec__.origin), module.__dict__)


own_popen = subprocess.Popen.__init__


def popen(self, args, *more, **kw):
    """a Python program that the program starts goes through this file as well"""
    if isinstance(args, (list, tuple)) and args and os.path.realpath(str(args[0])) == os.path.realpath(sys.executable):
        for i, a in enumerate(args[1:], 1):
            if not str(a).startswith('-'):
                if str(a).endswith('.py') and os.path.basename(str(a)) != os.path.basename(__file__):
                    args = list(args[:i]) + [os.path.abspath(__file__), name] + list(args[i:])
                break
            if str(a) in ('-c', '-m'):
                break
    own_popen(self, args, *more, **kw)


def install(which, folders=()):
    """from inside a program: install('avx512', [folder of its modules]) before these modules are imported"""
    global form, piece, name
    name, (form, piece) = which, FORM[which]
    piece = int(os.environ.get('SAME_PIECE') or piece)
    np.linalg.solve, np.linalg.inv, np.matmul, np.dot = solve, inv, matmul, dot
    import numpy._core.einsumfunc as inside
    if hasattr(inside, 'matmul'):                           # numpy 2.5.3; einsum without optimize is the same on all processors
        inside.matmul = inside_einsum
    subprocess.Popen.__init__ = popen
    import multiprocessing.context as mc                    # workers are forked, so that they carry the replaced calls (newer Pythons start them another way)
    if 'fork' in getattr(mc, '_concrete_contexts', {}) and mc._default_context._actual_context is None:
        mc._default_context._default_context = mc._concrete_contexts['fork']
    sys.meta_path.insert(0, Finder(list(folders)))
    if os.environ.get('SAME_REPORT'):
        atexit.register(lambda: [print('left to numpy: %d x %s' % (n, k), file=sys.stderr) for k, n in left.most_common(40)])


def main():
    which, program = sys.argv[1:3]
    folder = os.path.dirname(os.path.abspath(program))
    install(which, [folder])
    sys.argv = sys.argv[2:]
    sys.path[0:1] = [folder]
    import types
    m = types.ModuleType('__main__')
    m.__dict__.update(__file__=program, _same_matmul=any_matmul, _same_dot=method_dot, _same_power=any_power, __builtins__=__builtins__)
    sys.modules['__main__'] = m
    exec(code_of(program), m.__dict__)


if __name__ == '__main__':
    main()
