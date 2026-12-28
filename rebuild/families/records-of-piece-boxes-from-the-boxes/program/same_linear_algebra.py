#!/usr/bin/env python3
"""launch_same_linear_algebra_v1.py FORM PROGRAM.py ARGS ..      runs a numpy program so that its small linear algebra has the last digits of one kind of processor, whatever the processor is
FORM = avx512 (OPENBLAS_CORETYPE=SkylakeX) or avx2 (Haswell); numpy 2.5.3 with its own OpenBLAS is the pattern. The program itself stays as it is.
What is replaced: np.linalg.solve with one right side (complex up to 32 rows, real up to 24 and the even sizes to 32), np.linalg.inv (complex, up to 32 rows), and  A @ B, np.matmul, np.dot, A.dot(B) where one factor is complex and the sizes are at most 16
(any number of rows for matrix times vector). The @ in the program and in the modules of its folder is rewritten while they are loaded.
What is not covered stays with numpy; SAME_REPORT=1 prints at the end which calls these were (real matrices, larger sizes, svd, lstsq, eig ..). If only yes-or-no questions hang on them, the digits are safe.
Compile fixed_linear.c once:  cc -O2 -ffp-contract=off -shared -fPIC -o fixed_linear.so fixed_linear.c -lm   (beside this file, or SAME_LIB = its path)."""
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
LIB = ctypes.CDLL(os.environ.get('SAME_LIB') or os.path.join(HERE, 'fixed_linear.so'))
FORM = {'avx512': 0, 'avx2': 1}
left, form = collections.Counter(), 0
own_solve, own_inv, own_matmul, own_dot = np.linalg.solve, np.linalg.inv, np.matmul, np.dot


def at(a):
    return ctypes.c_void_p(a.ctypes.data)


def solve(a, b, *more, **kw):
    A, B = np.asarray(a), np.asarray(b)
    one = B.ndim == 1
    n = A.shape[-1]
    if not (more or kw) and A.ndim == 2 and B.ndim == 2 and 1 <= n <= 32 and A.shape[0] == n == B.shape[0] and B.shape[1] > 1 and 'c' in (A.dtype.kind, B.dtype.kind):          # several right sides
        Y = np.array(B, complex, order='C')
        A_ = np.ascontiguousarray(A, complex)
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


def matmul(a, b, *more, **kw):
    if more or kw or not (isinstance(a, np.ndarray) and isinstance(b, np.ndarray)) or a.ndim < 1 or b.ndim < 1 or 'c' not in (a.dtype.kind, b.dtype.kind) or a.dtype.kind == 'O' or b.dtype.kind == 'O':
        if isinstance(a, np.ndarray) and isinstance(b, np.ndarray):
            left['product', a.shape, b.shape, a.dtype.char + b.dtype.char] += 1
        return own_matmul(a, b, *more, **kw)
    A = a[None] if a.ndim == 1 else a
    B = b[:, None] if b.ndim == 1 else b
    n, k, m = A.shape[-2], A.shape[-1], B.shape[-1]
    if B.shape[-2] != k or k < 1 or (k > 16 and not (n == m == 1 and k <= 64)) or m > 16 or (n > 16 and m > 1) or n < 1 or m < 1:
        left['product', a.shape, b.shape, a.dtype.char + b.dtype.char] += 1
        return own_matmul(a, b)
    top = np.broadcast_shapes(A.shape[:-2], B.shape[:-2])
    loose = n == m == 1 and k > 1 and any(x.dtype.char == 'D' and x.strides[ax] != 16 for x, ax in ((A, -1), (B, -2)))     # vectors that do not lie densely in memory
    A = np.ascontiguousarray(np.broadcast_to(A, top + (n, k)), complex)
    B = np.ascontiguousarray(np.broadcast_to(B, top + (k, m)), complex)
    out = np.empty(top + (n, m), complex)
    a_, b_, o_ = A.reshape(-1, n, k), B.reshape(-1, k, m), out.reshape(-1, n, m)
    for i in range(len(a_)):
        if loose:
            LIB.strided_dot(k, at(a_[i]), at(b_[i]), at(o_[i]), form)
        else:
            LIB.small_product(n, k, m, at(a_[i]), at(b_[i]), at(o_[i]), form)
    if a.ndim == 1:
        out = out[..., 0, :]
    if b.ndim == 1:
        out = out[..., 0]
    return out[()] if out.ndim == 0 else out


def dot(a, b, *more, **kw):
    if not more and not kw and isinstance(a, np.ndarray) and isinstance(b, np.ndarray) and 1 <= a.ndim <= 2 and 1 <= b.ndim <= 2:
        return matmul(a, b)
    return own_dot(a, b, *more, **kw)


def any_matmul(a, b):
    """the operator @ for whatever stands beside it"""
    return matmul(a, b) if isinstance(a, np.ndarray) and isinstance(b, np.ndarray) else a @ b


class Rewrite(ast.NodeTransformer):
    def visit_BinOp(self, node):
        self.generic_visit(node)
        if isinstance(node.op, ast.MatMult):
            return ast.copy_location(ast.Call(ast.Name('_same_matmul', ast.Load()), [node.left, node.right], []), node)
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
        module.__dict__.update(_same_matmul=any_matmul, _same_dot=method_dot)
        exec(code_of(module.__spec__.origin), module.__dict__)


own_popen = subprocess.Popen.__init__


def popen(self, args, *more, **kw):
    """a Python program that the program starts goes through this file as well"""
    if isinstance(args, (list, tuple)) and args and os.path.realpath(str(args[0])) == os.path.realpath(sys.executable):
        for i, a in enumerate(args[1:], 1):
            if not str(a).startswith('-'):
                if str(a).endswith('.py') and os.path.basename(str(a)) != os.path.basename(__file__):
                    args = list(args[:i]) + [os.path.abspath(__file__), {0: 'avx512', 1: 'avx2'}[form]] + list(args[i:])
                break
            if str(a) in ('-c', '-m'):
                break
    own_popen(self, args, *more, **kw)


def install(which, folders=()):
    """from inside a program: install('avx512', [folder of its modules]) before these modules are imported"""
    global form
    form = FORM[which]
    np.linalg.solve, np.linalg.inv, np.matmul, np.dot = solve, inv, matmul, dot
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
    m.__dict__.update(__file__=program, _same_matmul=any_matmul, _same_dot=method_dot, __builtins__=__builtins__)
    sys.modules['__main__'] = m
    exec(code_of(program), m.__dict__)


if __name__ == '__main__':
    main()
