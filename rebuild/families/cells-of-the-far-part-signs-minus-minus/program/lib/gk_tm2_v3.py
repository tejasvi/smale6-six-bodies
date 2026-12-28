"""gk_tm2_v1 with the slope matrix computed by a small C kernel (the same whole numbers)"""
import ctypes
import os
import sys
from array import array
HERE = os.path.dirname(os.path.abspath(__file__))
if sys.path[0] != HERE:
    sys.path.insert(0, HERE)
import gk_tm2_v1 as T1
from gk_tm2_v1 import *            # noqa: F401,F403

SC = T1.SC
NCALL = [0, 0]
_OP = {'add': 2, 'sub': 3, 'mul': 4, 'neg': 5, 'conj': 6}
_so = os.path.join(os.environ.get('KERNEL_DIR', HERE), 'cb_tm2k_v1.so')
_lib = ctypes.CDLL(_so) if os.path.exists(_so) and os.environ.get('CB_TM2K', '1') != '0' else None
if _lib is not None:
    _lib.tm2_parts.restype = ctypes.c_int
_CACHE = [None, None, None, None]  # (F rows, slopes, flat F, flat slopes) of the latest leaf, compared by identity


def _limbs(vals):
    return b''.join([int(v).to_bytes(32, 'little', signed=True) for v in vals])   # OverflowError when out of range -> fallback


def flat(roots):
    """hash-consed postorder DAG of the given CE trees: (nn, op, a, b, cst limbs, root indices)"""
    idx, hc = {}, {}
    op, A, B, cst = bytearray(), array('i'), array('i'), []

    def node(key, o, a, b):
        i = hc.get(key)
        if i is None:
            i = len(op)
            hc[key] = i
            op.append(o); A.append(a); B.append(b)
        return i
    for r in roots:
        st = [r]
        while st:
            e = st[-1]
            ie = id(e)
            if ie in idx:
                st.pop(); continue
            t = e[0]
            if t == 'cst':
                key = (0, e[1], e[2])
                if key not in hc:
                    cst.append(e[1]); cst.append(e[2])
                    idx[ie] = node(key, 0, len(cst) // 2 - 1, 0)
                else:
                    idx[ie] = hc[key]
                st.pop(); continue
            if t == 'var':
                idx[ie] = node((1, e[1]), 1, e[1], 0)
                st.pop(); continue
            o = _OP[t]
            x = idx.get(id(e[1]))
            if o >= 5:
                if x is None:
                    st.append(e[1]); continue
                idx[ie] = node((o, x), o, x, 0)
            else:
                y = idx.get(id(e[2]))
                if x is None or y is None:
                    if y is None:
                        st.append(e[2])
                    if x is None:
                        st.append(e[1])
                    continue
                idx[ie] = node((o, x, y), o, x, y)
            st.pop()
    return len(op), bytes(op), A.tobytes(), B.tobytes(), _limbs(cst) or b'\0' * 64, array('i', [idx[id(r)] for r in roots]).tobytes()


def kparts(D, slopes):
    """(rc, YF, M) from the kernel: rc 0 ok, 1 = a value left the 2^249 range, 9 = no library / k > 4"""
    k, n = D['k'], D['n']
    if _lib is None or k > 4:
        return 9, None, None
    m2 = 2 * n
    try:
        if _CACHE[0] is not D['F'] or _CACHE[1] is not slopes:
            _CACHE[0], _CACHE[1] = None, None
            _CACHE[2] = flat(list(D['F'][:n]))
            _CACHE[3] = flat([slopes[i][j] for i in range(n) for j in range(n)])
            _CACHE[0], _CACHE[1] = D['F'], slopes
        fF, fS = _CACHE[2], _CACHE[3]
        X = T1.Ctx(k, D['h'])
        W = D.get('W')
        Wb = _limbs([W[j][p] for j in range(m2) for p in X.P]) if W else None
        out1, out2 = ctypes.create_string_buffer(32 * m2), ctypes.create_string_buffer(32 * m2 * m2)
        rc = _lib.tm2_parts(k, n, _limbs(D['h']), _limbs([1 + X.hsum + X.qsum]), _limbs(D['pc']), _limbs(D['cR']), _limbs(D['cI']),
                            _limbs([D['V'][j][t] for j in range(m2) for t in range(k)]), Wb, _limbs(D['rR']), _limbs(D['rI']),
                            _limbs([v for row in D['Y'] for v in row]), _limbs([v for t in range(k) for row in D['Y1'][t] for v in row]),
                            fF[0], fF[1], fF[2], fF[3], fF[4], fF[5], fS[0], fS[1], fS[2], fS[3], fS[4], fS[5], out1, out2)
    except OverflowError:
        rc = 1
    if rc != 0:
        return rc, None, None
    NCALL[0] += 1
    a, b = out1.raw, out2.raw
    f = int.from_bytes
    YFm = [f(a[32 * i:32 * i + 32], 'little', signed=True) for i in range(m2)]
    Mm = [[f(b[32 * (i * m2 + j):32 * (i * m2 + j) + 32], 'little', signed=True) for j in range(m2)] for i in range(m2)]
    return 0, YFm, Mm


def parts(D, slopes):
    rc, YFm, Mm = kparts(D, slopes)
    if rc != 0:
        NCALL[1] += 1
        return T1.parts(D, slopes)
    return YFm, Mm


def kcheck(D, slopes):             # = gk_tm2_v1.kcheck on this module's parts
    n = D['n']
    m2 = 2 * n
    YFm, Mm = parts(D, slopes)
    r = list(D['rR']) + list(D['rI'])
    worst = 0.0
    ok = True
    for a in range(m2):
        lhs = YFm[a] * SC + sum(Mm[a][b] * r[b] for b in range(m2))
        rhs = r[a] * SC
        if not lhs < rhs:
            ok = False
        worst = max(worst, lhs / rhs)
    ok = ok and all(x > 0 for x in r)
    return ok, worst


def tune(D, slopes, iters=40, grow=1.25):   # = gk_tm2_v1.tune, except: a box whose enclosures leave the kernel range (2^249 at scale 2^80) fails
    # at once with worst = inf instead of continuing in Python (search order only; such a box never passed)
    n = D['n']
    m2 = 2 * n
    r = [1] * m2
    worst = None
    for it in range(iters):
        D['rR'], D['rI'] = r[:n], r[n:]
        rc, YFm, Mm = kparts(D, slopes)
        if rc == 1 and os.environ.get("CB_TM2K_OVF") != "python":
            return False, float("inf"), r
        if rc != 0:
            NCALL[1] += 1
            YFm, Mm = T1.parts(D, slopes)
        T = [YFm[a] * SC + sum(Mm[a][b] * r[b] for b in range(m2)) for a in range(m2)]
        worst = max(T[a] / (r[a] * SC) for a in range(m2))
        if all(T[a] < r[a] * SC for a in range(m2)):
            return True, worst, r
        if it >= 8 and worst > 1e6:
            return False, worst, r
        r = [max(r[a], (int(grow * 1000) * T[a]) // (1000 * SC) + 1) for a in range(m2)]
    return False, worst, r
