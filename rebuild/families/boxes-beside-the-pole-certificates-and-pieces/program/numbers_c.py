"""The two C programs of this folder, compiled at the first call and loaded: numbers.c (double precision in a fixed order) and
rowtest.c (whole numbers).  The variable BOXES_LIB is set by make.py for its own processes: the folder with the two compiled
libraries and the unpacked tables of data/fit.xz.  Who sets it by hand has to lay all of them there (unpack in certificate.py)."""
import ctypes
import os
import subprocess

HERE = os.path.dirname(os.path.abspath(__file__))
LIB = {}


def doubles(v):
    return (ctypes.c_double * len(v))(*v)


def ints(v):
    return (ctypes.c_int * len(v))(*v)


def compile_into(folder):
    """numbers.so and rowtest.so; the instructions of this processor make them faster and change no digit"""
    for name in ('numbers', 'rowtest'):
        for own in (['-march=native'], []):
            p = subprocess.run([os.environ.get('CC', 'cc'), '-O3', '-ffp-contract=off'] + own + ['-shared', '-fPIC', '-o', os.path.join(folder, name + '.so'), os.path.join(HERE, name + '.c'), '-lm'], stderr=subprocess.PIPE)
            if p.returncode == 0:
                break
        else:
            raise SystemExit('the C compiler says: ' + p.stderr.decode()[:500])


def library(name):
    if name not in LIB:
        L = LIB[name] = ctypes.CDLL(os.path.join(os.environ['BOXES_LIB'], name + '.so'))
        if name == 'numbers':
            L.size.restype, L.size.argtypes = ctypes.c_double, [ctypes.c_double, ctypes.c_double]
        else:
            L.memory.restype, L.memory.argtypes = ctypes.c_void_p, [ctypes.c_size_t]
            LIB['room'] = (ctypes.c_void_p(L.memory(1 << 30)), ctypes.c_size_t(1 << 30))
    return LIB[name]


def size(z):
    return library('numbers').size(z.real, z.imag)


def flat(z):
    return [x for v in z for x in (v.real, v.imag)]


def solve(A, b, form):
    """A x = b for complex numbers, A by rows"""
    x = doubles(flat(b))
    if library('numbers').solve(len(b), doubles(flat(A)), x, form):
        raise ValueError('solve')
    return [complex(x[2 * i], x[2 * i + 1]) for i in range(len(b))]
