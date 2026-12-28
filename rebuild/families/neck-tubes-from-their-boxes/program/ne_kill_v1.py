#!/usr/bin/env python3
"""ne_kill_v1.py = nt_kill_v1.py / ns_kill_v1.py on the E-PINS (pv0 = e, pv1 = s, pv2 = v; base ln_ptm_ne_v1.base_trace_e):
kill programs of the kinds NTep and NSep (K route; fam_ne_kills_v1), Yc = X + e^2 Yp, dom 1 - e^6 X^3 (NT) / 1 - e^6 s^12 X^3 (N0), Wi.
nt_kill_v1 text follows (generic parts unchanged):
nt_kill_v1.py: kill program, record seeds and kill atoms of the NT septic kind FNTp (K route), with the
 the
generic parts are copied from it unchanged).  The caller sets ln_ptm_v2.set_sc(96) first.

Program inputs: pv0 = g, pv1 = s (NT), pv2 = v, pv3 = U2, pv4 = V3 (U tube zero), fv0..5 = X, Yp, P12, P13, C23, Wi; base =
ln_ptm_nt_v1.base_trace_nt (e = g^6, G = g^30 s^12).
K route (the only one: T2 = |Im M5| / |M5| vanishes at v = 0 by symmetry):
  K3 = kTn L0x - T num, K3f = -kTn L0x - T num, with the EXACT g-divided forms of fam_nt_kills_v1 (nt_kills_codegen_v1):
  L0x = g^36 L0n / L0d, num = g^36 numn, so K3 = g^36 K3P / L0d, K3f = g^36 K3fP / L0d,
  K3P = kTn L0n - T numn L0d, K3fP = -kTn L0n - T numn L0d; normalizations [K3P, K3fP] and [K3P rcp(L0d), K3fP rcp(L0d)].
  nz: U2, U3c = iu U2 + G V3, X, Yc = X + g^12 Yp (L0d = +-U2^2 U3c^2 X^2 Yc^2); dom: 1 - g^36 X^3 (= 1 - x^3), Wi.
KO = [K3P, K3fP, K3R, K3fR] + nz + dom; DENS = [L0d] (rcp seed 1; seed 0 = 1/3 of the base trace)."""
import hashlib
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'ptmlib'))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.dirname(HERE))
import ln_ptm_v2 as LN  # noqa: E402
import ptmc1_base_v1 as B  # noqa: E402
import ptmc1_rb_v2 as RB2  # noqa: E402
import ln_ptm_ne_v1 as NE  # noqa: E402
import fam_ne_kills_v1 as FK  # noqa: E402

FROZEN = ()
for _fp, _h in FROZEN:
    with open(_fp, 'rb') as _f:
        _sha = hashlib.sha256(_f.read()).hexdigest()[:16]
    if _sha != _h:
        raise RuntimeError('nt_kill_v1: %s sha16 %s != %s' % (_fp, _sha, _h))

CHARTS = ('NTep', 'NSep')
SEED_DEG = int(os.environ.get('NECK1H_SEED_DEG', '0'))
SEED_Q = int(os.environ.get('NECK1H_SEED_Q', '0'))


def prune(nodes, outs):
    """drop the nodes not reachable from outs (back-offset format of ln_ptm_v2.Prog); returns (nodes2, remap)"""
    n = len(nodes)
    need = [False] * n
    stack = list(outs)
    while stack:
        i = stack.pop()
        if need[i]:
            continue
        need[i] = True
        nd = nodes[i]
        t = nd[0]
        if t in ('add', 'sub', 'mul'):
            stack += [i - nd[1], i - nd[2]]
        elif t in ('neg', 'norm'):
            stack.append(i - nd[1])
        elif t == 'smul':
            stack.append(i - nd[2])
        elif t == 'rcp':
            stack.append(i - nd[1])
        elif t not in ('fv', 'pv', 'bv', 'cst'):
            raise ValueError(nd)
    remap = {}
    out = []
    for i in range(n):
        if not need[i]:
            continue
        nd = nodes[i]
        t = nd[0]
        j = len(out)
        if t in ('add', 'sub', 'mul'):
            nd2 = (t, j - remap[i - nd[1]], j - remap[i - nd[2]])
        elif t in ('neg', 'norm'):
            nd2 = (t, j - remap[i - nd[1]])
        elif t == 'smul':
            nd2 = (t, nd[1], j - remap[i - nd[2]])
        elif t == 'rcp':
            nd2 = (t, j - remap[i - nd[1]], nd[2])
        else:
            nd2 = nd
        remap[i] = j
        out.append(nd2)
    return out, remap


def rcp(P, x, k):
    return LN.T(P, P.node1('rcp', x.i, k))


def _pw(x, k):
    r = None
    b = x
    while k:
        if k & 1:
            r = b if r is None else r * b
        k >>= 1
        if k:
            b = b * b
    return r


def kill_prog_full(ch):
    """K-route kill program of NTep / NSep on the e-pins (fam_ne_kills_v1; K3 = e^6 (s^4) K3P / (L0d numd))"""
    if ch not in CHARTS:
        raise ValueError(ch)
    P = LN.Prog()
    Bq = NE.base_trace_e(P)
    U2, V3 = LN.pv(P, 3), LN.pv(P, 4)
    Z = [LN.fv(P, j) for j in range(6)]
    e, G, iu, s = Bq['e'], Bq['G'], Bq['iu'], Bq['s']
    T, kTn = Bq['T'], Bq['kTn']
    X, Yp, P12, P13, C23, Wi = Z
    U3c = iu * U2 + G * V3
    CHK = {nm: Bq[nm].i for nm in ('e', 's', 'v', 'G', 'm1', 'm2', 'm3', 't', 'T', 'kTn', 'Pv', 'iu', 'S12')}
    CHK.update(U2=U2.i, V3=V3.i, U3c=U3c.i)
    if ch == 'NTep':
        V = dict(e=e, S12=Bq['S12'], m3=Bq['m3'], P=Bq['Pv'], U2=U2, V3=V3, X=X, Yp=Yp, P12=P12, P13=P13, C23=C23, Wi=Wi, iu=iu)
        M5n, M5d, L0n, L0d, numn = FK.kills_NTep(V)
        numd = None
        domv = [1 - _pw(e, 6) * _pw(X, 3), Wi]                               # 1 - x^3, x = e^2 X
    else:
        V = dict(e=e, s=s, m3=Bq['m3'], P=Bq['Pv'], U2=U2, V3=V3, X=X, Yp=Yp, P12=P12, P13=P13, C23=C23, Wi=Wi, iu=iu)
        M5n, M5d, L0n, L0d, numn, numd = FK.kills_NSep(V)
        domv = [1 - _pw(e, 6) * _pw(s, 12) * _pw(X, 3), Wi]                  # 1 - x^3, x = e^2 s^4 X
    Yc = X + _pw(e, 2) * Yp
    nzv = [U2, U3c, X, Yc]
    if numd is None:
        K3P = kTn * L0n - T * (numn * L0d)
        K3fP = -(kTn * L0n) - T * (numn * L0d)
        DK = L0d
    else:
        K3P = kTn * (L0n * numd) - T * (numn * L0d)
        K3fP = -(kTn * (L0n * numd)) - T * (numn * L0d)
        DK = L0d * numd
    dens = [DK]
    rL0 = rcp(P, DK, 1)
    K3R, K3fR = K3P * rL0, K3fP * rL0
    head = [K3P, K3fP, K3R, K3fR]
    lay = {'pin': 'NE', 'chart': ch, 'K': [(0, 1), (2, 3)]}
    n0 = len(head)
    lay['nz'] = list(range(n0, n0 + len(nzv)))
    lay['dom'] = list(range(n0 + len(nzv), n0 + len(nzv) + len(domv)))
    KOt = head + nzv + domv
    CHK.update(L0n=L0n.i, L0d=L0d.i, numn=numn.i, rDK=rL0.i, K3P=K3P.i, K3fP=K3fP.i, K3R=K3R.i, K3fR=K3fR.i, Yc=Yc.i)
    nodes, remap = prune(P.nodes, [x.i for x in KOt])
    KO = [remap[x.i] for x in KOt]
    CHK = {nm: remap[i] for nm, i in CHK.items() if i in remap}
    return nodes, KO, CHK, [remap[d.i] for d in dens], lay


def kill_prog(ch):
    KP, KO, _, _, _ = kill_prog_full(ch)
    return KP, KO


_CACHE = {}


def _prog(ch):
    if (ch, LN.SC) not in _CACHE:
        _CACHE[(ch, LN.SC)] = kill_prog_full(ch)
    return _CACHE[(ch, LN.SC)]


def seeds_for(ly, ch, rec, pins, deg=None, q=None):
    """seed pairs for the record: seed 0 = 1/3, then 1/d at the tube centre (inv_newton of total degree deg) for d in DENS"""
    KP, KO, CHK, DENS, lay = _prog(ch)
    s3 = B.mk(ly, *LN.SEED3)[0]
    cen, _ = B.mkAll(ly, rec['cen'])
    dummy = [s3] + [B.cst(ly.ONE, 0)] * len(DENS)
    res, _ = B.evalP(ly, KP, list(cen), pins, dummy)
    seeds = [LN.SEED3]
    dg = deg if deg else (SEED_DEG if SEED_DEG > 0 else ly.d)
    qq = SEED_Q if q is None else q
    for k in DENS:
        dm = B.nodeAt(res, k)
        sd = LN.inv_newton(ly, LN.trunc_deg(ly, (dm[0], dm[1]), dg), dg)
        if qq > 0:
            sd = LN.round_pair(ly, sd, qq)
        seeds.append((sd[0], sd[1]))
    return seeds


def best_ge(ly, x):
    if x[2] >= ly.HALF:
        return 0
    r0 = abs(B.dig0(ly, x[0]))
    i0 = abs(B.dig0(ly, x[1]))
    R = B.nsub(B.l1N(ly, x[0]) + B.l1N(ly, x[1]), r0 + i0) + x[3]
    l = math.isqrt(r0 * r0 + i0 * i0) - R
    return l if l > 0 else 0


def model_diag(ly, x):
    r0 = abs(B.dig0(ly, x[0]))
    i0 = abs(B.dig0(ly, x[1]))
    R = B.nsub(B.l1N(ly, x[0]) + B.l1N(ly, x[1]), r0 + i0) + x[3]
    sc = float(2 ** ly.SC)
    return math.isqrt(r0 * r0 + i0 * i0) / sc, R / sc, x[2] < ly.HALF


def _ge_atom(ly, outs, k):
    l = best_ge(ly, outs[k])
    if l and RB2.kaB(ly, outs, ('ge', ('out', k), l)):
        return ('ge', ('out', k), l)
    return None


def kill_report(ly, ch, rec, pins):
    """dict: eval flag, nz / dom flags, K atoms (or None), K normalization index, margins, diagnostics"""
    KP, KO, CHK, DENS, lay = _prog(ch)
    outs, gok = RB2.tubeOutsT(ly, KP, KO, rec['cen'], rec['rad'], pins, rec['seed'])
    rep = {'eval': gok, 'T2': None, 'K': None, 'k': None, 'diag': [model_diag(ly, o) for o in outs] if gok else []}
    if not gok:
        return rep
    nz = [_ge_atom(ly, outs, k) for k in lay['nz']]
    dom = [_ge_atom(ly, outs, k) for k in lay['dom']]
    rep['nzok'] = [a is not None for a in nz]
    rep['domok'] = [a is not None for a in dom]
    if not (all(nz) and all(dom)):
        return rep
    best = None
    for j, (ka, kb) in enumerate(lay['K']):
        a = _ge_atom(ly, outs, ka)
        b = _ge_atom(ly, outs, kb)
        if a and b:
            ca = model_diag(ly, outs[ka])[0]
            cb = model_diag(ly, outs[kb])[0]
            marg = min(a[2] / (ca * 2 ** ly.SC), b[2] / (cb * 2 ** ly.SC))
            if best is None or marg > best[0]:
                best = (marg, j, a, b)
    if best is not None:
        rep['K'] = [best[2], best[3]] + nz + dom
        rep['k'] = best[1]
        rep['Kmargin'] = best[0]
    return rep


def atoms_for(ly, ch, rec, pins, prefer='K'):
    rep = kill_report(ly, ch, rec, pins)
    return rep['K']


SEED_DEGS = [int(v) for v in os.environ.get('NECK1H_SEED_DEGS', '2,4,6,0').split(',') if v.strip()]


def kill_record(ly, ch, rec, pins, prefer='K', degs=None, q=30):
    """(seeds, atoms) for one F record, smallest seed degree first; (last seeds, None) if no whole-tube kill"""
    seeds = None
    for dg in (degs or SEED_DEGS):
        seeds = seeds_for(ly, ch, rec, pins, deg=dg if dg > 0 else ly.d, q=q)
        r2 = dict(rec)
        r2['seed'] = seeds
        at = atoms_for(ly, ch, r2, pins, prefer)
        if at is not None:
            return seeds, at
    return seeds, None
