"""Certificates of the test with moduli HE1H1.ModE4V1.modS and its exact twin."""
import os
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'he1'))
import modkill3_v1 as K3   # noqa: E402
import modkill2_v1 as K2   # noqa: E402
import leafkit_mirror_v1 as M  # noqa: E402
import leafkit_float_v1 as FL  # noqa: E402
import leafkit_mirror_v2 as M2  # noqa: E402
import leafkit_mirror_v3 as M3  # noqa: E402

U32 = 2 ** 32


def _ivs(box_int, tc):
    iv = [(F(C - H, U32), F(C + H, U32)) for (C, H) in box_int]
    X2 = iv[0]
    if tc:
        T = iv[1]; X3 = M.addI(X2, T)
    else:
        X3 = iv[1]; T = M.subI(X3, X2)
    return X2, X3, T, iv[2], iv[3], iv[4], iv[5]


def _bounds(box_int, tc):
    X2, X3, T, U2, V2, U3, V3 = _ivs(box_int, tc)
    if tc:
        Be, me = M3.b3_of_T(X2, T, U2, V2, U3, V3, exact=True)
        fl = lambda I: (float(I[0]), float(I[1]))
        Bf, mf = M3.b3_of_T(fl(X2), fl(T), fl(U2), fl(V2), fl(U3), fl(V3), exact=False)
    else:
        bx = (X2, X3, U2, V2, U3, V3)
        Be = M2.EX.b3_of(bx, 'S'); me = M2.EX.mbox(Be)
        fb = tuple((float(lo), float(hi)) for lo, hi in bx)
        Bf = M2.FLT.b3_of(fb, 'S')
    Ee = K2.mkExt(M, F(1), U2, V2, U3, V3)
    Ef = K2.mkExt(FL, 1.0, (float(U2[0]), float(U2[1])), (float(V2[0]), float(V2[1])), (float(U3[0]), float(U3[1])),
                  (float(V3[0]), float(V3[1])))
    return Be, me, Ee, Bf, Ef


def payload_mod(box_int, tc, cap=4000):
    Be, me, Ee, Bf, Ef = _bounds(box_int, tc)
    st = {'cap': cap}
    t = K3._search(Bf, Ef, Be, Ee, me, 0, st)
    if t is None:
        return None
    v, n = K2.encode(t)
    return v, n


def modS_exact(box_int, tc, s):
    Be, me, Ee, _, _ = _bounds(box_int, tc)
    return K3.mchk3(48, Be, Ee, me, s)
