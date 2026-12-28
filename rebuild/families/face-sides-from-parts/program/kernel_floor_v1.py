"""one of the programs behind write_sides.py; README.md says what they do"""
import inspect, textwrap
import numpy as np
import hp_kernel_v2 as HK
_src = textwrap.dedent(inspect.getsource(HK.KernelX.cell))
def _rep(a, b, n=1):
    global _src
    assert _src.count(a) == n, (a, _src.count(a)); _src = _src.replace(a, b)
_rep('def cell(s, p0, H, x0, facs=(1.3, 1.7), certout=False, its=5, box_int=None):', 'def cellf(s, p0, H, x0, floor, facs=(1.3, 1.7), certout=False, its=5, box_int=None):')
_rep('        d = s.pack(cen, Yd, pdy)'[4:], '        rmin = np.array([float(v) for v in floor(cen)]) / 2.0 ** 64; d = s.pack(cen, Yd, pdy)'[4:])
_rep('rad = 1.2 * f * Af + 1e-18', 'rad = np.maximum(1.2 * f * Af + 1e-18, rmin)')
_rep('rad = f * DG.solve_real(np.eye(2 * N) - Bf, Af)', 'rad = np.maximum(f * DG.solve_real(np.eye(2 * N) - Bf, Af), rmin)')
_ns = dict(HK.__dict__); exec(_src, _ns); cellf = _ns['cellf']
def floor_of(cen0, ts0, rin0, mul=1.05):

    D0 = [[dict(zip(ts0, cen0[j][q])) for q in (0, 1)] for j in range(6)]
    def f(cen):
        o = []
        for q in (0, 1):
            for j in range(6):
                a, b = cen[j][q], D0[j][q]; l1 = sum(abs(a.get(t, 0) - b.get(t, 0)) for t in set(a) | set(b)); o.append((l1 + rin0[6 * q + j]) * mul + 2)
        return o
    return f
