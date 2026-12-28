"""make_fit.py KIND OUT.npz | --join A.npz B.npz D.npz OUT.xz : how data/fit.xz was made (needs numpy; not needed to write the texts)

The matrices are the least-squares fits of polynomials of degree 8, 10 and 12 (centre) and 5, 6 and 7 (inverse) at Chebyshev nodes, computed
by numpy.linalg.pinv on each kind of processor.  On one machine with AVX-512 the kinds are told apart by the environment, set before python starts:
  a  OPENBLAS_CORETYPE=SkylakeX
  b  OPENBLAS_CORETYPE=SkylakeX OPENBLAS_L2_SIZE=2048
  d  OPENBLAS_CORETYPE=Haswell OPENBLAS_L2_SIZE=512 NPY_DISABLE_CPU_FEATURES="X86_V4 AVX512_ICL AVX512_SPR"
always with OPENBLAS_NUM_THREADS=1.  Made with numpy 2.5.3 and its OpenBLAS 0.3.34."""
import lzma
import struct
import sys

import numpy as np

monomials = lambda n: [(a, b, g - a - b) for g in range(n + 1) for a in range(g + 1) for b in range(g - a + 1)]
values = lambda points, terms: np.multiply.reduce(points[:, None, :] ** np.array(terms)[None, :, :], axis=2)
grid = lambda x: np.array([[u, v, w] for u in x for v in x for w in x])
if sys.argv[1] != '--join':
    R = {'few': np.linalg.pinv(values(grid((-.9, 0, .9)), monomials(2)))}
    for dc, dy in ((8, 5), (10, 6), (12, 7)):
        U = grid(np.cos(np.pi * (np.arange(dc + 3) + .5) / (dc + 3)))
        R.update({'nodes%d' % dc: U, 'start%d' % dc: values(U, monomials(2)), 'centre%d' % dc: np.linalg.pinv(values(U, monomials(dc))), 'inverse%d-%d' % (dc, dy): np.linalg.pinv(values(U, monomials(dy)))})
    np.savez(sys.argv[2], **R)
else:
    T = {k: np.load(f) for k, f in zip('abd', sys.argv[2:5])}
    with lzma.open(sys.argv[5], 'wt', preset=6) as o:
        for n in T['a'].files:
            B = {k: np.ascontiguousarray(T[k][n]).astype('<f8').tobytes() for k in 'abd'}
            rows, columns = T['a'][n].shape
            whole = {k: struct.unpack('<%dq' % (rows * columns), B[k]) for k in 'abd'}
            o.write('%s %s %d %d - %s\n' % (n, ''.join(k for k in 'abd' if B[k] == B['a']), rows, columns, B['a'].hex()))
            for k in 'bd':
                if B[k] != B['a'] and (k == 'b' or B['d'] != B['b']):
                    o.write('%s %s %d %d a %s\n' % (n, ''.join(q for q in 'bd' if B[q] == B[k]), rows, columns, ' '.join(str(v - u) for u, v in zip(whole['a'], whole[k]))))
