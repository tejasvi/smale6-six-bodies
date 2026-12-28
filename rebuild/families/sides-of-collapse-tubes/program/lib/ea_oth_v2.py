import sys, os; sys.dont_write_bytecode = True; sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
from fractions import Fraction as Q
import numpy as np, ea_side_v1 as E, ea_lin_v1 as LN, ea_half_v1 as EH
from ea_side_v1 import ONE, KR, IR
def oth_re(TT):

    if TT.box[4] + TT.box[5] > 1 << 64: return None, -1.
    A, ef, eo = TT.envs(); I = LN.PR[TT.cls] + [('inv', 8), ('mul', 9, 10)]
    try: fl = E.frun(A, I, ef)
    except AssertionError: return None, -2.
    z = fl[11]; s = 1 if z.c0().real > 0 else -1; m = float(EH.low(z, np.array([0. if s > 0 else np.pi]))[0]); rel = m / max(abs(z.c0()), 1e-300)
    if m <= 0: return None, rel
    r, D = E.exact(I, eo, fl, TT.TS)
    if r is None: return None, -3.
    h = EH.hp(KR, IR, r[11], z.c0(), (s, 0)); return ((D, h), rel) if Q(h[2], 1 << h[3]) > Q(h[4], ONE) else (None, -4.)
