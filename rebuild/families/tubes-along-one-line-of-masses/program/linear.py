"""Linear algebra in a fixed order (linear.c), so that the last digits do not depend on the processor. linear.c is compiled at the first call; CHAIN_LIB = a folder that holds linear_<sum>.so already."""
import ctypes
import hashlib
import os
import shutil
import subprocess
import sys
import tempfile
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))


def library():
    folder = os.environ.get('CHAIN_LIB') or os.path.join(tempfile.gettempdir(), 'chain_%d' % os.getuid())
    with open(os.path.join(HERE, 'linear.c'), 'rb') as f:
        so = os.path.join(folder, 'linear_%s.so' % hashlib.sha256(f.read()).hexdigest()[:12])
    if not os.path.exists(so):
        cc = shutil.which(os.environ.get('CC', 'cc')) or shutil.which('gcc') or shutil.which('clang')
        if not cc:
            sys.exit('a C compiler (cc, gcc or clang) is needed for program/linear.c')
        os.makedirs(folder, exist_ok=True)
        new = '%s.%d' % (so, os.getpid())
        for own in (['-march=native'], []):
            r = subprocess.run([cc, '-O3', '-ffp-contract=off'] + own + ['-shared', '-fPIC', '-o', new, os.path.join(HERE, 'linear.c'), '-lm'], stderr=subprocess.PIPE)
            if r.returncode == 0:
                break
        else:
            sys.exit(r.stderr.decode())
        os.replace(new, so)
    return ctypes.CDLL(so)


LIB = library()


def at(a):
    return ctypes.c_void_p(a.ctypes.data)


def solve(A, b):
    """y with A y = b"""
    A, y = np.ascontiguousarray(A, complex), np.array(b, complex)
    LIB.solve_one(len(y), at(A), at(y), 0)
    return y


def inverse(A):
    A = np.ascontiguousarray(A, complex)
    Y = np.empty_like(A)
    if LIB.inverse(1, len(A), at(A), at(Y), 0):
        raise ValueError
    return Y
