import sys
sys.dont_write_bytecode = True
import numpy as np
import hkill_emit_v5 as V5
from hkill_emit_v5 import *


def rootp6(o):

    c = np.maximum(o.a, 1e-300)[None, :]; one = np.zeros((1, PM8.shape[1])); one[0, MON.index((0, 0, 0))] = 1.; b_ = lambda v: v[9] + v[5] - v[6]; d_ = lambda v: b_(v) ** 2 - 4 * v[9] * v[5]; vc = o.floats13(c, one); bc, dc = b_(vc)[0], d_(vc)[0]; qc = np.sqrt(complex(dc)); qc = -qc if (bc * np.conj(qc)).real < 0 else qc
    if abs(dc) == 0: raise ValueError('double root at the centre')
    root = lambda v: -2 * v[5] / (b_(v) + np.sqrt(d_(v) / dc) * qc)
    cf = PI8 @ root(o.floats13(np.maximum(o.a + o.b * NODE8, 1e-300), PM8)); R, I = EC.shortc(complex(cf[0]), 40); uc = complex(R, I) / 2.0 ** 64; dd = {t: complex(x / uc) for t, x in zip(MON, cf)}
    return R, I, EC.chunk(dd, MON, 0, W9, 64), EC.chunk(dd, MON, 1, W9, 64), root(o.v)


NODE8, PM8, PI8 = H1.NODE8, H1.PM8, H1.PI8; H1.Kill.rootp = rootp6
solve = V5.solve; lean_dat = V5.lean_dat; work = V3.work

if __name__ == '__main__':
    A = sys.argv; from multiprocessing import get_context; L = open(A[2]).read().splitlines(); dp = int(A[5]) if len(A) > 5 else 0; s = [0, 0, 0, 0]
    with get_context('fork').Pool(int(A[4])) as p, open(A[3], 'w') as f:
        for tg, nd, n, op, w, sec in p.imap_unordered(work, [(l, dp) for l in L]): print(tg, nd, 'pieces %d' % n, 'open %d' % op, '%.0f s' % sec, ' | '.join(x if isinstance(x, str) else 'X %s W %s' % x for x in w), sep='\t', file=f, flush=True); s[0] += 1; s[1] += n; s[2] += op == 0; s[3] += n == 1 and op == 0
    print(A[2].split('/')[-1], 'tubes %d, pieces %d, closed completely %d, of these whole %d' % tuple(s))
