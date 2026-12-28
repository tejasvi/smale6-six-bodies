#!/usr/bin/env python3
"""certificates.py MODE KIND SLIM.json.xz OUT LIB LANES : the certificates of the boxes that the slim file marks with MODE + KIND (its field k).
A box of three parameters and an approximate solution x at its centre give: the solution as a polynomial of degree 8 in the parameters (fit through 11 x 11 x 11 points, each by Newton's method), the inverse of the derivative as a polynomial of degree 3,
and radii for which the contraction test holds; the test itself is done in whole numbers. Boxes that hold two or three solutions close together are treated by the equations for their mean and differences.
MODE cf = the fits in C (cellf_v1.c), MODE np = the same steps in numpy. x is the point after the last Newton step at the centre, so this step is not done again (centre_kept.c); in the modes cs and ns x is the start of that step.
A few boxes were made in yet another way: for them the slim file holds the differences to the certificate made here, in units of the last place (field e)."""
import sys, os, inspect, textwrap, ctypes, json, lzma, pickle, re
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import plain as PL
sys.set_int_max_str_digits(0)
FULL, FAST = (48., 24., 12., 8., 6., 4., 3., 2., 1.7), (3., 1.7)      # factors of the radii: all are tried and the best is kept; the short list is for boxes where none of the long one holds
def setup(mode, lib):
    sys.path.insert(0, lib); import pk2fast_v3 as F, pk2fast_v4 as F4
    src = textwrap.dedent(inspect.getsource(F.Kernel.cell)); a = 'if best and best[1]: break'; z = 'x0, r0 = s.zero(p0, x0)'; assert src.count(a) == 1 and src.count(z) == 1
    def fn(s): ns = dict(F.__dict__); exec(compile(s, 'cell', 'exec'), ns); return ns['cell']
    if mode == 'np': src = src.replace(z, 'x0 = np.asarray(x0, complex); r0 = 0.')
    class K4(F4.Kernel):
        def newton(s, Xb, Pm, its=30, tol=1e-15):      # stops when it no longer improves
            Xb = Xb.copy(); pv = 9e9
            for it in range(its):
                f, J = s.FJ(Xb, Pm); d = np.linalg.solve(J, f[..., None])[..., 0]; Xb = Xb - d; m = float(np.max(np.max(np.abs(d), 1) / np.maximum(1., np.max(np.abs(Xb), 1))))
                if not np.isfinite(m) or m <= max(tol, 2e-14) or (it >= 2 and m < 1e-9 and m > .2 * pv): break
                pv = m
            f, J = s.FJ(Xb, Pm); return Xb, np.max(np.abs(f), 1), J
    if mode == 'np': K4.cell = fn(src)
    K4.cellw = fn(src.replace(a, 'pass'))
    if mode == 'cs': import cellf_v1; assert cellf_v1.on(F, F4, K4) is not False
    if mode == 'cf':
        h = ctypes.CDLL(lib + '/centre_kept.so', mode=ctypes.RTLD_GLOBAL); import cellf_v1; assert cellf_v1.on(F, F4, K4) is not False; L = F.Kernel._cellf; h.centre_kept_set.argtypes = [ctypes.c_void_p]; h.centre_kept_set(ctypes.cast(L.cf_newton, ctypes.c_void_p))
    return K4
class Rows:
    """the equations of a cell for one, two and three solutions at once"""
    def __init__(s, K4, d, lib, w): s.K4, s.d, s.lib, s.w, s.k = K4, d, lib, w, {}; s.base = w + '/rows_mono.py'; open(s.base, 'w').write(d['rows_tree'])
    def get(s, kind, J):
        q = (kind, J if kind != 'one' else -1)
        if q not in s.k:
            f = s.base if kind == 'one' else '%s/rows_%s_J%d.py' % (s.w, kind, J)
            if kind != 'one': t = s.d['pair_template'] if kind == 'two' else s.d.get('triple_template') or open(s.lib + '/triple_template_v1.txt').read(); t = re.sub(r"'[^'\n]*/pair_common_v1\.py'", repr(s.lib + '/pair_common_v1.py'), t); open(f, 'w').write(t % dict(name=os.path.basename(f), base='rows_mono.py', basepath=s.base, tag='zl', J=J))
            s.k[q] = s.K4(f, 8, 3, 10, 6)
        return s.k[q]
    def cert(s, b):
        kind, J, ci, hi, x = b; K = s.get(kind, J); p0, H = [c / 2 ** 64 for c in ci], [h / 2 ** 64 for h in hi]; x = np.array(x); q = K.cellw(p0, H, x, facs=FULL, certout=True)
        if q['rc'] != 0 and kind != 'one': q = K.cell(p0, H, x, facs=FAST, certout=True)
        return {k: q['cert'][k] for k in ('pcs', 'radN', 'rinN', 'cen_st', 'Y_st')}
if __name__ == '__main__':
    mode, kind, slim, out, lib, L = sys.argv[1:7]; d = PL.unpack(json.loads(lzma.open(slim).read())); rows, d = (dict(d['cell'], rows_tree=d['rows'] or d['cell'].get('rows_tree')), d['cell']) if 'cell' in d and 'rows' in d else (d, d); B = d['boxes'] if 'boxes' in d else d['leaves']; S = [PL.spot(b) for b in B]; X = sorted((i for i, b in enumerate(B) if b['C'].get('k') == mode + kind), key=lambda i: (S[i][0], S[i][1], i)); n = len(X); L = max(1, min(int(L), n // 20 + 1)); K4 = setup(mode, lib); kids = []
    for k in range(L):
        p = os.fork()
        if p: kids.append(p); continue
        try: w = '%s.w%d' % (out, k); os.makedirs(w); R = Rows(K4, rows, lib, w); r = {}
        except BaseException as e: print('part %d: %r' % (k, e), file=sys.stderr); os._exit(1)
        try:
            for i in X[n * k // L:n * (k + 1) // L]: C = R.cert(S[i]); r[i] = PL.add(C, B[i]['C']['e']) if 'e' in B[i]['C'] else C
            pickle.dump(r, open('%s.%d' % (out, k), 'wb')); os._exit(0)
        except BaseException as e: print('part %d: %r' % (k, e), file=sys.stderr); os._exit(1)
    if sum(os.waitpid(p, 0)[1] != 0 for p in kids): sys.exit('certificates: a part ended with a fault')
    r = {}; [r.update(pickle.load(open('%s.%d' % (out, k), 'rb'))) for k in range(L)]; pickle.dump(r, open(out, 'wb')); print('certificates', mode + kind, len(r))
