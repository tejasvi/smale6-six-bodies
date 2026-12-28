import os
import sys
import json
import numpy as np

S = 'BOXLIB'
sys.path.insert(0, S + '/d3np_end/adisc')
sys.path.insert(0, S + '/d3np_adisc')
import ptm_adisc_v1 as P
import ptm_ref_v1 as R
from ptm_pp_gen_v1 import to_model, newton

M1C, M2C = 450971566, 268435456
HQ = int(round(0.005 * 2 ** 30))
TARGET = 1.7684162560306358 - 0.050589781509766216j

def rho(t):
    return (t ** 3 - 1j) / (t ** 3 + 1j)

def uroots(m1, m2, t):
    m3 = 1 - m1 - m2
    z = rho(t)
    return np.roots([m1 * m2 ** 2 * z ** 2, 2 * m1 ** 2 * m2 * z, m1 ** 3 + (m2 ** 3 + m3 ** 3) * z ** 2,
                     2 * m1 * m2 ** 2 * z, m1 ** 2 * m2])

def arc_u2(m1, m2, t, t0=0.7, nsub=40):

    cur = min(uroots(m1, m2, t0), key=lambda v: abs(v * v - TARGET))
    for s in np.linspace(t0, t, nsub)[1:]:
        cur = min(uroots(m1, m2, s), key=lambda v: abs(v - cur))
    return cur

def shear_grad(t, m1=M1C / 2 ** 30, m2=M2C / 2 ** 30, eps=1e-6):
    a0 = arc_u2(m1, m2, t) ** 2
    g1 = (arc_u2(m1 + eps, m2, t) ** 2 - arc_u2(m1 - eps, m2, t) ** 2) / (2 * eps)
    g2 = (arc_u2(m1, m2 + eps, t) ** 2 - arc_u2(m1, m2 - eps, t) ** 2) / (2 * eps)
    return a0, g1, g2

# ---------------------------------------------------------------- sheared setup (generator extension, own file)
def setup_shear(m1c, m2c, hq, acr, aci, g1, g2, radii, d, dY, SC, s, N):

    G = P.G
    ly = R.Lay(3, d, SC, s)
    sh = SC - 30
    ONE = 1 << SC
    pdat = [ly.pack({(0, 0, 0): m1c << sh, (1, 0, 0): hq << sh}), ly.pack({(0, 0, 0): m2c << sh, (0, 1, 0): hq << sh}),
            ly.pack({(0, 0, 0): ONE - ((m1c + m2c) << sh), (1, 0, 0): -(hq << sh), (0, 1, 0): -(hq << sh)})]
    pm = [R.cm_mk(ly, p, 0)[0] for p in pdat]
    T0, T1, T2 = P.torus3(N)
    hd = hq / 2 ** 30
    G.clear()
    G.update(ly=ly, pm=pm, T=(T0, T1, T2), N=N, d=d, dY=dY, SC=SC, s=s, m1c=m1c / 2 ** 30, m2c=m2c / 2 ** 30, hd=hd,
             ac=complex(acr, aci) / 2 ** 30, ra=max(radii), pins_r={}, b_info={}, systems={}, ksys={},
             shear=(complex(g1), complex(g2)))
    g1q = (int(round(g1.real * hd * 2 ** 30)), int(round(g1.imag * hd * 2 ** 30)))
    g2q = (int(round(g2.real * hd * 2 ** 30)), int(round(g2.imag * hd * 2 ** 30)))
    G['shear_q'] = (g1q, g2q)
    gs1 = complex(g1q[0], g1q[1]) / 2 ** 30 / hd if hd else 0
    gs2 = complex(g2q[0], g2q[1]) / 2 ** 30 / hd if hd else 0
    G['shear'] = (gs1, gs2)
    for r in radii:
        raq = int(round(r * 2 ** 30))
        pa, oka = R.cm_mk(ly, ly.pack({(0, 0, 0): acr << sh, (1, 0, 0): g1q[0] << sh, (0, 1, 0): g2q[0] << sh,
                                       (0, 0, 1): raq << sh}),
                          ly.pack({(0, 0, 0): aci << sh, (1, 0, 0): g1q[1] << sh, (0, 1, 0): g2q[1] << sh}))
        m1v = m1c / 2 ** 30 + hd * T0
        m2v = m2c / 2 ** 30 + hd * T1
        av = complex(acr, aci) / 2 ** 30 + hd * (gs1 * T0 + gs2 * T1) + (raq / 2 ** 30) * T2
        qv = m1v * av + m2v
        qm, ok1 = R.cm_mul(ly, pm[0], pa)
        qm = R.cm_add(qm, pm[1])
        seed, seedD = to_model(ly, P.taylor3(1 / qv, N, d)[0])
        inv, ok2 = R.cm_rcp(ly, qm, seed)
        m3a, ok3 = R.cm_mul(ly, pm[2], pa)
        pb, ok4 = R.cm_mul(ly, m3a, inv)
        pb = R.cm_neg(pb)
        G['pins_r'][r] = pm + [pa, pb]
        G['b_info'][r] = dict(ok=bool(oka and ok1 and ok2 and ok3 and ok4), b_err=pb[3] / ONE, raq=raq)
    return G

def base_shear(sm, sa, T=None):
    G = P.G
    T0, T1, T2 = G['T'] if T is None else T
    m1 = G['m1c'] + G['hd'] * sm * T0
    m2 = G['m2c'] + G['hd'] * sm * T1
    m3 = 1 - m1 - m2
    g1, g2 = G.get('shear', (0, 0))
    a = G['ac'] + G['hd'] * sm * (g1 * T0 + g2 * T1) + G['ra'] * sa * T2
    b = -m3 * a / (m1 * a + m2)
    return [m1, m2, m3, a, b]

def install_shear():
    P.base = base_shear

# ---------------------------------------------------------------- classes at a disc centre
FIB042 = S + '/d3np_size/fibres2/np_MM_0.42_0.25_0.33_t0.5.json'

def tracked_states(ts):

    sys.path.insert(0, S + '/d3np_tunk')
    import tunk_v1 as TK
    E = TK.Ext(FIB042)
    out = {}
    for direction in (1, -1):
        st_d = E.st0
        cur = E.t0
        for t in sorted([q for q in ts if (q - E.t0) * direction >= 0], key=lambda q: abs(q - E.t0)):
            st_d, _, _ = TK.track(E, st_d, np.linspace(cur, t, max(2, int(abs(t - cur) / 0.01) + 1)).astype(complex))
            cur = t
            U = st_d['U']
            a_t = arc_u2(0.42, 0.25, t) ** 2
            k = int(np.argmin(np.abs(U ** 2 - a_t)))
            sel = np.where(E.iu == k)[0]
            out[float(t)] = dict(k=k, a=complex(U[k] ** 2), x=st_d['x'][sel].copy(), y=st_d['y'][sel].copy(),
                                 g=st_d['g'][:, sel].copy())
    return out

def classes_at(stt):

    import adisc_r_v1 as AR
    G = P.G
    m = (G['m1c'], G['m2c'], 1 - G['m1c'] - G['m2c'])
    A = AR.AF(m, np.arange(len(stt['x'])), None)
    st, ok = A.solve(G['ac'], dict(x=stt['x'], y=stt['y'], g=stt['g']))
    bc = [np.asarray(v, dtype=complex).reshape(1) for v in P.base(0.0, 0.0, T=(np.zeros(1), np.zeros(1), np.zeros(1)))]
    out = []
    for j in range(len(st['x'])):
        x, y = complex(st['x'][j]), complex(st['y'][j])
        h = {'12': complex(st['g'][0][j]), '13': complex(st['g'][1][j]), '23': complex(st['g'][2][j])}
        chart = tuple(k for k in ('12', '13', '23') if abs(1 / h[k]) < 0.5)
        z0 = [x, y] + [(1 / h[k] if k in chart else h[k]) for k in ('12', '13', '23')]
        sysm = P.system_for(chart)
        z = [np.array([v]) for v in z0]
        z, err = newton(sysm, z, bc, iters=8)
        out.append(dict(chart=chart, z0=[complex(v[0]) for v in z],
                        move=float(max(abs(complex(v[0]) - w) for v, w in zip(z, z0))), res=float(err)))
    return out, bool(ok)
