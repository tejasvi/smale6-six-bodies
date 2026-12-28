"""settings.py: the matrix library inside numpy (OpenBLAS) and numpy itself choose their code by the processor, and with it the last digits. These lines choose it in
its place: A = with AVX-512, B = without, C = with AVX-512 and the larger second cache of another maker. data/trees.xz names the setting of each tree.
The block lengths of OpenBLAS follow the second cache and no switch sets them: the setting A has the published digits only on an AMD processor with 1024 KB."""
import os, re, sys

SETTING = {'A': dict(OPENBLAS_CORETYPE='SkylakeX'),
           'B': dict(OPENBLAS_CORETYPE='Haswell', OPENBLAS_L2_SIZE='512', NPY_DISABLE_CPU_FEATURES='X86_V4 AVX512_ICL AVX512_SPR'),
           'C': dict(OPENBLAS_CORETYPE='SkylakeX', OPENBLAS_L2_SIZE='2048')}


def avx512():
    """does this processor have AVX-512"""
    try:
        with open('/proc/cpuinfo') as f:
            return ' avx512f' in f.read()
    except OSError:
        return False


def amd_1024():
    """an AMD processor with a second cache of 1024 KB (on AMD the line cache size of /proc/cpuinfo is the second cache): only there the kernel SkylakeX
    of OpenBLAS takes the block lengths of the setting A"""
    try:
        with open('/proc/cpuinfo') as f:
            t = f.read()
    except OSError:
        return False
    return 'AuthenticAMD' in t and re.search(r'^cache size\s*:\s*1024 KB$', t, re.M) is not None


def surroundings(setting):
    """what a process of this setting gets; without AVX-512 the processor's own form in place of A or C, for its commands would end the process"""
    env = {k: v for k, v in os.environ.items() if not k.startswith(('OPENBLAS_', 'NPY_', 'OMP_', 'MKL_'))}
    env.update(SETTING['B' if setting != 'B' and not avx512() else setting], OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1')
    return env


def missing(used):
    """code 3 and a line when files of a setting were written that the processor cannot follow"""
    used = set(used)
    if used & set('AC') and not avx512():
        sys.stderr.write('no AVX-512 on this processor: files with a certificate of the settings A or C have other last digits than the published ones\n')
        return 3
    if 'A' in used and not amd_1024():
        sys.stderr.write('not an AMD processor with a second cache of 1024 KB: files with a certificate of the setting A have other last digits than the published ones\n')
        return 3
    return 0
