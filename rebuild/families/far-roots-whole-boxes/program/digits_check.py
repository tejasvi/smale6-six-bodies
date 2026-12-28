"""The two kinds of last digits, and what a reader has to know when they cannot be ours.

The column "digits" of the tables says which kind made a file: d = as on processors with AVX-512, h = as on those without.
With the compiled small_steps.so the program writes out these steps itself, and any processor with AVX2 will do.
Without it numpy's library has to take the kernels SkylakeX (for d, needs AVX-512) or Haswell (for h)."""
import ctypes
import glob
import os

WANT = {'d': 'SkylakeX', 'h': 'Haswell'}


def steps():
    return os.path.isfile(os.path.join(os.environ.get('KERNELS', os.path.dirname(os.path.abspath(__file__))), 'small_steps.so'))


def settings(digits):
    """the part of the environment that decides about the last digits; it has to stand before Python loads numpy"""
    if steps():
        return {'DIGITS': digits}
    e = {'DIGITS': digits, 'OPENBLAS_CORETYPE': WANT[digits]}
    if digits == 'h':
        e['NPY_DISABLE_CPU_FEATURES'] = 'X86_V4 AVX512_ICL AVX512_SPR'
    return e


def before(digits):
    """stops with a sentence where the processor cannot run the kernels"""
    if steps() or digits != 'd':
        return
    try:
        with open('/proc/cpuinfo') as f:
            flags = next((l for l in f if l.startswith('flags')), None)
    except OSError:
        return
    if flags is not None and ' avx512f' not in flags:
        raise SystemExit('without small_steps.so this file (digits d) needs a processor with AVX-512, and this one has none')


def kernels():
    """the name of the kernels that numpy uses now"""
    import numpy
    for p in glob.glob(os.path.join(os.path.dirname(os.path.dirname(numpy.__file__)), 'numpy.libs', '*openblas*')):
        for name in ('scipy_openblas_get_corename64_', 'scipy_openblas_get_corename', 'openblas_get_corename64_', 'openblas_get_corename'):
            try:
                f = getattr(ctypes.CDLL(p), name)
            except (OSError, AttributeError):
                continue
            f.restype = ctypes.c_char_p
            return f().decode()
    return 'of another library'


def after(digits):
    """a sentence if the last digits hang on numpy's library and it has not the right kernels, else nothing"""
    if steps():
        return ''
    k = kernels()
    if k == WANT[digits]:
        return ''
    return 'WRITTEN, but with other kernels (%s in place of %s): the last digits can differ from the published files' % (k, WANT[digits])
