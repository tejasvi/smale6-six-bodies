import sys
import numpy as np
import ptm_ref_v1 as R
from ptm_dsl_v1 import B as Builder
S = ''

class System:

    def __init__(self, ONE, nf, builder_fn):
        self.Bd = Builder(ONE, nf)
        self.F = builder_fn(self.Bd)
        self.n = nf
        zero = self.Bd.cst(0, 0)
        self.J = [[self.Bd.d(f, j) if self.Bd.d(f, j) is not None else zero for j in range(nf)] for f in self.F]
        self.Fprog, posF = self.Bd.emit(self.F)
        self.Fo = [posF[o] for o in self.F]
        flat = [o for row in self.J for o in row]
        self.Jprog, posJ = self.Bd.emit(flat)
        self.Jo = [[posJ[o] for o in row] for row in self.J]

    def Fnum(self, fv, pv):
        return self.Bd.evaluate(self.F, fv, pv, [])

    def Jnum(self, fv, pv):
        flat = [o for row in self.J for o in row]
        vals = self.Bd.evaluate(flat, fv, pv, [])
        n = self.n
        return [[vals[i * n + j] for j in range(n)] for i in range(n)]

def newton(sysm, z, pv, iters=6):
    n = sysm.n
    for _ in range(iters):
        F = sysm.Fnum(z, pv)
        J = sysm.Jnum(z, pv)
        shp = np.broadcast(*z, *[np.asarray(p) for p in pv]).shape
        Fm = np.stack([np.broadcast_to(np.asarray(f, dtype=complex), shp) for f in F], -1)
        Jm = np.stack([np.stack([np.broadcast_to(np.asarray(J[i][j], dtype=complex), shp) for j in range(n)], -1) for i in range(n)], -2)
        dz = np.linalg.solve(Jm, Fm[..., None])[..., 0]
        z = [z[k] - dz[..., k] for k in range(n)]
    return (z, np.max(np.abs(dz)))
from newton_same_v1 import newton_same
newton = newton_same(newton)
