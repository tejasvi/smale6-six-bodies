#!/usr/bin/env python3
"""pairs.py: certificates for a PAIR of roots of the mixed quartic over a box (statement QCertProp B Dq of the Lean file DblQS.QSide2V1).

One quadratic factor of the quartic is enclosed over the box by a certificate of the program CollQ.RowsQV1.prog (lib/rowsQ_prog_v1.json);
from the enclosures of its coefficients q0 and q1 follows a rectangle for both roots y, with w = y - q1/2 and w^2 = q0 + q1^2/4:
(Re w)^2 = (|u| + Re u)/2, (Im w)^2 = (|u| - Re u)/2, all in whole numbers at scale 2^64.  This rectangle must lie in the wanted one.

A task is one JSON line: "id", "B" = [l0, h0, l1, h1, l2, h2] (whole numbers), "Dq" = [rl, rh, il, ih] (the wanted rectangle),
"hint" = [re, im] (where the pair lies).  A box whose rectangle does not fit is halved along the axis with the largest motion of the
pair, up to QS_ADAPT times.  With QS_LEAN=1 the program writes Lean modules QS_SRC/QS_NS/RUN/M<QS_MBASE + n>.lean, each closed when it
holds QS_PER_MOD leaves, one theorem hq_<leaf> a leaf and one for a halved box.
usage: pairs.py TASKS.jsonl OUT.jsonl RUN
"""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import json  # noqa: E402
import math  # noqa: E402
import re  # noqa: E402
import sys  # noqa: E402
import time  # noqa: E402

import numpy as np  # noqa: E402

LIB = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lib')
sys.path[:0] = [LIB]
import mixtm4_twin_v1 as T  # noqa: E402
import mixcore_twin_v4 as C  # noqa: E402
import twin_fast_v2 as TF  # noqa: E402
TF.install(T)
import mixcheckE_twin_v1 as E  # noqa: E402
import mixfact_twin_v1 as F  # noqa: E402

sys.set_int_max_str_digits(0)
OFF = 1 << 100
S = 64
ONE = 1 << S
RQ = os.path.join(LIB, 'rowsQ_prog_v1.json')
KITMOD = {160: ('MixTMKitLok160V1', 'MixTMKits5'), 192: ('MixTMKitLok192V1', 'MixTMKitsW192')}
_KITS = {}


def kits(W, top):
    if (W, top) not in _KITS:
        _KITS[(W, top)] = [T.mk_kit(g, S, W) for g in range(top + 1)]
    return _KITS[(W, top)]


def cdiv(a, b):
    return -((-a) // b)


def isqrt_ceil(n):
    assert n >= 0
    r = math.isqrt(n)
    return r if r * r >= n else r + 1


def rnd20(v):
    if v == 0:
        return 0
    ex = math.frexp(abs(v))[1]
    q = 2.0 ** (ex - 20)
    return int(round(round(v / q) * q * ONE))


def q60(v):
    return int(round(v * 2 ** 60)) << 4


def coeffs(r2, r3, s):
    t = s ** 3
    p0 = 1 + 1j * t
    c = 1 - 1j * t
    p1 = r2 * c
    return np.array([p1 * p1, 2 * p0 * p1, p0 * p0 + r2 * p1 * p1 + r3 ** 3 * c * c, 2 * r2 * p0 * p1, r2 * p0 * p0], dtype=complex)


def rem_y(A, xbar, dl, q0, q1):
    lin = np.poly1d([dl, xbar])
    G = np.poly1d([0j])
    for k, a in enumerate(A):
        G = G + a * lin ** (4 - k)
    c = [complex(v) for v in G.coeffs]
    c = [0j] * (5 - len(c)) + c
    for i in range(3):
        c[i + 1] += c[i] * q1
        c[i + 2] += c[i] * q0
    return np.array([c[4], c[3]])


def polish(A, xbar, dl, q):
    q = np.array(q, dtype=complex)
    J = None
    for _ in range(8):
        Fv = rem_y(A, xbar, dl, q[0], q[1])
        hh = 1e-7
        J = np.zeros((2, 2), dtype=complex)
        for j in range(2):
            e = np.zeros(2, dtype=complex)
            e[j] = hh
            J[:, j] = (rem_y(A, xbar, dl, *(q + e)) - rem_y(A, xbar, dl, *(q - e))) / (2 * hh)
        dq = np.linalg.solve(J, -Fv)
        q = q + dq
        if np.max(np.abs(dq)) < 1e-15:
            break
    return q, J


def pc_h_of_B(B):
    pc, h = [], []
    for a in range(3):
        lo, hi = B[2 * a] - OFF, B[2 * a + 1] - OFF
        assert hi > lo, ('empty axis', a)
        c = (lo + hi) // 2
        pc.append(c)
        h.append(max(hi - c, c - lo))
    return pc, h


def boxok(pc, h):
    return all(h[a] > 0 and pc[a] - h[a] + OFF >= 0 for a in range(3))


def leB(B, pc, h):
    return all(pc[a] - h[a] + OFF <= B[2 * a] and B[2 * a + 1] <= pc[a] + h[a] + OFF for a in range(3))


def real_box(B):
    return [(B[2 * a] - OFF) / ONE for a in range(3)], [(B[2 * a + 1] - OFF) / ONE for a in range(3)]


def pair_at(p, ref):
    r = np.roots(coeffs(*p))
    od = sorted(range(4), key=lambda q: abs(r[q] - ref))
    return [r[od[0]], r[od[1]]], [r[od[2]], r[od[3]]]


def pair_samples(B, hint):
    lo, hi = real_box(B)
    cen = [(lo[a] + hi[a]) / 2 for a in range(3)]
    pr0, oth0 = pair_at(cen, hint)
    m0 = 0.5 * (pr0[0] + pr0[1])
    out = [(cen, pr0, oth0)]
    for i in range(3):
        for j in range(3):
            for k in range(3):
                p = [lo[0] + (hi[0] - lo[0]) * i / 2, lo[1] + (hi[1] - lo[1]) * j / 2, lo[2] + (hi[2] - lo[2]) * k / 2]
                pr, oth = pair_at(p, m0)
                out.append((p, pr, oth))
    return out


def split_axis(B, hint):
    """the axis whose face-centre samples move the pair roots most"""
    lo, hi = real_box(B)
    cen = [(lo[a] + hi[a]) / 2 for a in range(3)]
    pr0, _ = pair_at(cen, hint)
    m0 = 0.5 * (pr0[0] + pr0[1])
    best, ba = -1.0, 0
    for a in range(3):
        mv = 0.0
        for v in (lo[a], hi[a]):
            p = list(cen)
            p[a] = v
            pr, _ = pair_at(p, m0)
            mv = max(mv, min(abs(pr[0] - pr0[0]) + abs(pr[1] - pr0[1]), abs(pr[0] - pr0[1]) + abs(pr[1] - pr0[0])))
        if mv > best:
            best, ba = mv, a
    return ba


def halves(B, a):
    lo, hi = B[2 * a], B[2 * a + 1]
    m = (lo + hi) // 2
    L, H = list(B), list(B)
    L[2 * a + 1] = m
    H[2 * a] = m
    return L, H


def one_cert(prog, pout, cfg, W, pc6, h6, x0, Y0):
    cd, yd, gR, gM = cfg
    Ks = kits(W, max(cfg))
    xs = [(int(round(z.real * ONE)), int(round(z.imag * ONE))) for z in x0]
    ysq = [[(rnd20(Y0[a, b].real), rnd20(Y0[a, b].imag)) for b in range(2)] for a in range(2)]
    X, Y = C.newton(Ks, 6, 2, cd, yd, pc6, h6, xs, ysq, prog, pout)
    ok, worst, A, Bm = C.checkCore(Ks[gR], Ks[gM], Ks[cd], Ks[yd], 6, 2, prog, pout, pc6, h6, [1] * 2, [1] * 2, X, Y, detail=True)
    rR = [max(1, 3 * A[i]) for i in range(2)]
    rI = [max(1, 3 * A[2 + i]) for i in range(2)]
    ok, worst, A, Bm = C.checkCore(Ks[gR], Ks[gM], Ks[cd], Ks[yd], 6, 2, prog, pout, pc6, h6, rR, rI, X, Y, detail=True)
    if not ok and worst < 8:
        rad = rR + rI
        for _ in range(8):
            imgv = [A[i] + sum(Bm[i][j] * rad[j] for j in range(4)) // ONE + 1 for i in range(4)]
            rad = [max(1, (5 * v) // 4) for v in imgv]
            if max(rad) > 1 << 400:   # the iteration for the radii diverges
                ok = False
                break
            try:
                ok, worst, A, Bm = C.checkCore(Ks[gR], Ks[gM], Ks[cd], Ks[yd], 6, 2, prog, pout, pc6, h6, rad[:2], rad[2:], X, Y,
                                               detail=True)
            except (OverflowError, ZeroDivisionError):
                ok = False
                break
            if ok:
                rR, rI = rad[:2], rad[2:]
                break
    if not ok:
        return dict(ok=False, worst=float(worst))
    okE, worstE, _, _, envM = E.checkE(Ks[gR], Ks[gM], Ks[cd], Ks[yd], 6, 2, prog, pout, pc6, h6, rR, rI, X, Y, detail=True)
    if not okE:
        return dict(ok=False, worst=float(worstE), reason='checkE twin fails after checkCore pass')
    KM = Ks[gM]
    assert KM.S == S
    HD = [F.hull_data(KM, C.getD(envM, 6 + j, T.czero)) for j in range(2)]
    assert all(F.hullB(KM, C.getD(envM, 6 + j, T.czero), HD[j]) for j in range(2)) and all(d[2] == S for d in HD)
    return dict(ok=True, worst=float(worstE), X=X, Y=Y, rR=rR, rI=rI, HD=HD)


def rect2(HD, xbn, xbin, dln):
    (a0, b0, _, r0, s0), (a1, b1, _, r1, s1) = HD
    X2 = ONE
    P1r, P1i = abs(a1) + r1, abs(b1) + s1
    uH = cdiv(4 * (a0 + r0) * X2 + P1r ** 2, 4 * X2)
    uL = (4 * (a0 - r0) * X2 - P1i ** 2) // (4 * X2)
    UI = cdiv(2 * (abs(b0) + s0) * X2 + P1r * P1i, 2 * X2)
    Um = isqrt_ceil(max(uH ** 2, uL ** 2) + UI ** 2)
    Wr = isqrt_ceil(cdiv((Um + uH) * X2, 2))
    Wi = isqrt_ceil(cdiv((Um - uL) * X2, 2))
    nums = (2 * xbn * X2 + dln * (a1 - r1 - 2 * Wr), 2 * xbn * X2 + dln * (a1 + r1 + 2 * Wr),
            2 * xbin * X2 + dln * (b1 - s1 - 2 * Wi), 2 * xbin * X2 + dln * (b1 + s1 + 2 * Wi))
    tight = [OFF + nums[0] // (2 * X2), OFF + cdiv(nums[1], 2 * X2), OFF + nums[2] // (2 * X2), OFF + cdiv(nums[3], 2 * X2)]
    return dict(P1r=P1r, P1i=P1i, uH=uH, uL=uL, UI=UI, Um=Um, Wr=Wr, Wi=Wi, nums=nums, tight=tight)


def rect2_ok(Dq, d, dln):
    """twin of DblQS.QSide2V1.rootRect2B (the data checks are by construction; the containment is checked here)"""
    X2 = ONE
    n = d['nums']
    return (dln > 0 and 2 * (Dq[0] - OFF) * X2 <= n[0] and n[1] <= 2 * (Dq[1] - OFF) * X2 and 2 * (Dq[2] - OFF) * X2 <= n[2] and
            n[3] <= 2 * (Dq[3] - OFF) * X2)


def pm_json(p):
    return [int(p.v), int(p.e), int(p.bd)]


def lit(v):
    return str(v) if v >= 0 else '(' + str(v) + ')'


def ct_lean(z):
    pm = lambda p: '⟨%s, %d, %d⟩' % (lit(p.v), p.e, p.bd)  # noqa: E731
    return '(%s, %s)' % (pm(z[0]), pm(z[1]))


def lean_name(x):
    return re.sub(r'[^A-Za-z0-9_]', '_', x)


def tile_block(j, rec, X, Y, dqn=None):
    """the declarations of one leaf inside a batch module; the q-side theorem is hq_<leaf id> (Dq = the tile's shared dqn if given)"""
    cd, yd, gR, gM = rec['cfg']
    args = 'K%d K%d K%d K%d K%d_lok K%d_lok' % (gR, gM, cd, yd, gR, gM)
    d, hd, t = rec['rect'], rec['HD'], 't%d_' % j
    env = '(envMof K%d K%d 2 %spc %sh %srR %srI (xR K%d K%d %sX))' % (gR, gM, t, t, t, t, gR, cd, t)
    hull = lambda k: '%s %s %d %d' % (lit(hd[k][0]), lit(hd[k][1]), hd[k][3], hd[k][4])  # noqa: E731
    data = '%d %d %s %s %d %d %d %d' % (d['P1r'], d['P1i'], lit(d['uH']), lit(d['uL']), d['UI'], d['Um'], d['Wr'], d['Wi'])
    return ['-- tile %s leaf %s: worst %.4f, tight root box [%.5f, %.5f] x [%.5f, %.5f]' % ((rec['id'], rec['path'] or '-', rec['worst'])
                                                                                       + tuple(rec['tight_real'])),
            'def %sB : M1LA.IBox := ⟨%s⟩' % (t, ', '.join(map(str, rec['B']))),
            ('def %sDq : M1LA.IR := ⟨%s⟩' % (t, ', '.join(map(str, rec['Dq']))) if dqn is None else '-- Dq: %s' % dqn),
            'def %spc : List Int := [%s]' % (t, ', '.join(map(lit, rec['pc']))),
            'def %sh : List Int := [%s]' % (t, ', '.join(map(lit, rec['h']))),
            'def %srR : List Nat := [%s]' % (t, ', '.join(map(str, rec['rR']))),
            'def %srI : List Nat := [%s]' % (t, ', '.join(map(str, rec['rI']))),
            'def %sX : List CT := [%s]' % (t, ', '.join(ct_lean(z) for z in X)),
            'def %sY : List (List CT) := [%s]' % (t, ', '.join('[' + ', '.join(ct_lean(z) for z in row) + ']' for row in Y)),
            'set_option maxHeartbeats 0 in',
            'theorem %sck : checkE %s 6 2 CollQ.RowsQV1.prog CollQ.RowsQV1.out %spc %sh %srR %srI %sX %sY = true := by decide +kernel'
            % (t, args, t, t, t, t, t, t),
            'set_option maxHeartbeats 0 in',
            '/-- the q side of census pair tile %s leaf %s -/' % (rec['id'], rec['path'] or '-'),
            'theorem hq_%s : CollQ.QCertProp %sB %s :=' % (lean_name(rec['leaf']), t, dqn or t + 'Dq'),
            ('  DblQS.QSide2V1.qCertProp_of_rowsQ2 %s rfl rfl rfl DblQS.QSide2V1.hpQ %spc %sh %srR %srI %sX %sY rfl rfl rfl rfl %sck '
             '%sB %s') % (args, t, t, t, t, t, t, t, t, dqn or t + 'Dq'),
            '    (by decide +kernel) (by decide +kernel) ⟨rfl, rfl, rfl⟩ %s %s' % (hull(0), hull(1)),
            '    (by decide +kernel) (by decide +kernel) %s (by decide +kernel)' % data, '']


def tree_lean(tr, lj):
    """the STree literal of a split tree (leaf boxes by name)"""
    if tr[0] == 'leaf':
        return '(.leaf t%d_B)' % lj[id(tr[1])]
    return '(.node %d %d %s %s)' % (tr[1], tr[2], tree_lean(tr[3], lj), tree_lean(tr[4], lj))


def tree_proof(tr, lj):
    """the CollQ.QCertProp proof term of the parent box from the leaf theorems along the split tree"""
    if tr[0] == 'leaf':
        return '(DblQS.CoverV1.qcert_mono (by decide +kernel) hq_%s)' % lean_name(tr[1]['leaf'])
    return '(DblQS.CoverV1.qcert_split %d %d %s %s)' % (tr[1], tr[2], tree_proof(tr[3], lj), tree_proof(tr[4], lj))


def batch_module(src, ns, run, name, tiles):
    """tiles = list of dicts {id, B, Dq (target or None), leaves: [(rec, X, Y)], tree}; leaves must all be ok"""
    mod = '%s.%s.%s' % (ns, run, name)
    km, kn = KITMOD[tiles[0]['leaves'][0][0]['W']]
    nl = sum(len(t['leaves']) for t in tiles)
    L = ['import DblQS.QSide2V1', 'import DblQS.CoverV1', 'import %s' % km, '', 'set_option autoImplicit false',
         'set_option maxRecDepth 100000', '',
         '/-! generated by dblQC1 py/dbl_qside_gen_v2.py: the q side (CollQ.QCertProp B Dq) of %d census pair tiles (%d leaves), each '
         'leaf from one quadratic-factor certificate of CollQ.RowsQV1.prog and the re / im root rectangle '
         '(DblQS.QSide2V1.qCertProp_of_rowsQ2), theorem hq_<leaf id>; a split tile also gets cover_<tile id> (DblQS.CoverV1.coverB '
         'of its split tree: the leaves cover B, see DblQS.CoverV1.cover_sound) and hq_<tile id> for the whole tile '
         '(DblQS.CoverV1.qcert_split / qcert_mono) -/' % (len(tiles), nl), '',
         'namespace %s' % mod, '', 'open MixTM5 MixTMC6 MixTMS %s' % kn, '', 'noncomputable section', '']
    j = 0
    names = []
    for k, t in enumerate(tiles):
        split = len(t['leaves']) > 1
        dqn = None
        L.append('-- census pair tile %s: %d leaf / leaves' % (t['id'], len(t['leaves'])))
        if t['Dq'] is not None:
            dqn = 'p%d_Dq' % k
            L.append('def p%d_Dq : M1LA.IR := ⟨%s⟩' % (k, ', '.join(map(str, t['Dq']))))
        lj = {}
        for rec, X, Y in t['leaves']:
            lj[id(rec)] = j
            L += tile_block(j, rec, X, Y, dqn)
            names.append('hq_' + lean_name(rec['leaf']))
            j += 1
        if split and dqn is not None:
            L += ['def p%d_B : M1LA.IBox := ⟨%s⟩' % (k, ', '.join(map(str, t['B']))),
                  'set_option maxHeartbeats 0 in',
                  '/-- the leaves of tile %s cover its box -/' % t['id'],
                  'theorem cover_%s : DblQS.CoverV1.coverB %s p%d_B = true := by decide +kernel' % (lean_name(t['id']), tree_lean(t['tree'], lj), k),
                  'set_option maxHeartbeats 0 in',
                  '/-- **the q side of census pair tile %s** (whole box, from its %d leaves) -/' % (t['id'], len(t['leaves'])),
                  'theorem hq_%s : CollQ.QCertProp p%d_B %s :=' % (lean_name(t['id']), k, dqn),
                  '  ' + tree_proof(t['tree'], lj), '']
            names += ['cover_' + lean_name(t['id']), 'hq_' + lean_name(t['id'])]
    L += ['end', '', 'end %s' % mod, '']
    L += ['#print axioms %s.%s' % (mod, n) for n in names]
    p = os.path.join(src, ns, run, name + '.lean')
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'x') as f:
        f.write('\n'.join(L) + '\n')
    return mod


class Gen:
    def __init__(self):
        self.cfg = tuple(int(v) for v in os.environ.get('QS_CFG', '5,2,9,5').split(','))
        self.W = int(os.environ.get('QS_W', '160'))
        self.dlfs = [float(v) for v in os.environ.get('QS_DLF', '1.0').split(',')]
        self.adapt = int(os.environ.get('QS_ADAPT', '0'))
        self.dqmax = float(os.environ['QS_DQMAX']) if os.environ.get('QS_DQMAX') else None   # tightest mode: max half-width
        d = json.load(open(RQ))
        assert d['k'] == 6 and d['n'] == 2 and d['out'] == [62, 60] and d['lean_module'] == 'CollQ.RowsQV1'
        self.prog, self.pout = [tuple(x) for x in d['ins']], d['out']

    def leaf(self, B, hint, target):
        t0 = time.time()
        pc3, h3 = pc_h_of_B(B)
        assert boxok(pc3, h3) and leB(B, pc3, h3)
        sm = pair_samples(B, hint)
        cen, pr0, oth0 = sm[0]
        xb0 = 0.5 * (pr0[0] + pr0[1])
        xbr, xbi = q60(xb0.real), q60(xb0.imag)
        xbar = complex(xbr, xbi) / ONE
        spread = max(abs(z - xbar) for _, pr, _ in sm for z in pr)
        gap = min(abs(z - w) for _, pr, oth in sm for z in pr for w in oth)
        A = coeffs(*cen)
        best, tries = None, []
        for dlf in self.dlfs:
            dl = q60(max(dlf * spread, 2.0 ** -40))
            dlv = dl / ONE
            ys = [(z - xbar) / dlv for z in pr0]
            q, J = polish(A, xbar, dlv, [-ys[0] * ys[1], ys[0] + ys[1]])
            pc6, h6 = pc3 + [xbr, xbi, dl], h3 + [0, 0, 0]
            r = one_cert(self.prog, self.pout, self.cfg, self.W, pc6, h6, q, np.linalg.inv(J))
            tr = dict(dlf=dlf, ok=r['ok'], worst=r['worst'])
            if r['ok']:
                d = rect2(r['HD'], xbr, xbi, dl)
                tg = d['tight']
                area = (tg[1] - tg[0]) * (tg[3] - tg[2]) / ONE ** 2
                inside = rect2_ok(target, d, dl) if target else (self.dqmax is None or
                                                                 max(tg[1] - tg[0], tg[3] - tg[2]) / 2 / ONE <= self.dqmax)
                tr.update(tight=[(v - OFF) / ONE for v in tg], inside=inside)
                if best is None or (inside, -area) > (best[0], -best[1]):
                    best = (inside, area, dlf, dl, pc6, h6, r, d)
            tries.append(tr)
        rec = dict(spread=spread, gap=gap, xbar=[xbar.real, xbar.imag], tries=tries, twin_s=round(time.time() - t0, 2))
        if best is None:
            rec.update(ok=False, reason='no passing cert')
            return rec
        inside, area, dlf, dl, pc6, h6, r, d = best
        rec.update(ok=inside, reason='' if inside else 'rectangle not inside the target', dlf=dlf, pc=pc6, h=h6, rR=r['rR'],
                   rI=r['rI'], worst=r['worst'], HD=[list(x) for x in r['HD']], rect={k: v for k, v in d.items() if k != 'nums'},
                   tight=d['tight'], tight_real=[(v - OFF) / ONE for v in d['tight']], _X=r['X'], _Y=r['Y'])
        rec['Dq'] = list(target) if target else d['tight']
        return rec

    def tile(self, B, hint, target, path, depth, out):
        rec = self.leaf(B, hint, target)
        rec['B'], rec['path'] = list(B), path
        if rec['ok'] or depth >= self.adapt:
            out.append(rec)
            return ('leaf', rec)
        a = split_axis(B, hint)
        lo_half, hi_half = halves(B, a)
        m = lo_half[2 * a + 1]
        tl = self.tile(lo_half, hint, target, path + 'xyz'[a] + 'l', depth + 1, out)
        th = self.tile(hi_half, hint, target, path + 'xyz'[a] + 'h', depth + 1, out)
        return ('node', a, m, tl, th)

    def utree(self, B, n, a, hint, target, path, out):
        """uniform pre-split along axes a, a+1, ... (n[a] pieces each) as chains of binary cuts, then adaptive leaves"""
        if a == 3:
            return self.tile(B, hint, target, path, 0, out)
        lo, hi = B[2 * a], B[2 * a + 1]
        cuts = [lo + (hi - lo) * k // n[a] for k in range(1, n[a])]

        def chain(Bc, cs, k):
            tag = path + ('XYZ'[a] + str(k) if n[a] > 1 else '')
            if not cs:
                return self.utree(Bc, n, a + 1, hint, target, tag, out)
            left, right = list(Bc), list(Bc)
            left[2 * a + 1] = cs[0]
            right[2 * a] = cs[0]
            return ('node', a, cs[0], self.utree(left, n, a + 1, hint, target, tag, out), chain(right, cs[1:], k + 1))
        return chain(list(B), cuts, 0)


def uniform(B, n):
    boxes = [list(B)]
    for a in range(3):
        nb = []
        for bx in boxes:
            lo, hi = bx[2 * a], bx[2 * a + 1]
            cuts = [lo + (hi - lo) * k // n[a] for k in range(n[a])] + [hi]
            for k in range(n[a]):
                c = list(bx)
                c[2 * a], c[2 * a + 1] = cuts[k], cuts[k + 1]
                nb.append(c)
        boxes = nb
    return boxes


def main():
    tfile, outp = sys.argv[1], sys.argv[2]
    run = sys.argv[3] if len(sys.argv) > 3 else 'R0'
    lean = os.environ.get('QS_LEAN', '') == '1'
    src = os.environ.get('QS_SRC', 'src')
    ns = os.environ.get('QS_NS', 'DblQS')
    per = int(os.environ.get('QS_PER_MOD', '100'))
    mbase = int(os.environ.get('QS_MBASE', '0'))
    spl = [int(v) for v in os.environ.get('QS_SPLIT', '1,1,1').split(',')]
    G = Gen()
    omega = complex(-0.5, math.sqrt(3) / 2)
    fo = open(outp, 'x')
    fm = open(outp + '.manifest.tsv', 'x') if lean else None
    mods, batch = [], []

    def flush():
        if not batch:
            return
        name = 'M%04d' % (mbase + len(mods))
        mod = batch_module(src, ns, run, name, batch)
        mods.append(mod)
        for t in batch:
            for rec, _, _ in t['leaves']:
                fm.write('\t'.join(['leaf', rec['leaf'], t['id'], mod, '%s.hq_%s' % (mod, lean_name(rec['leaf'])),
                                    ','.join(map(str, rec['B'])), ','.join(map(str, rec['Dq']))]) + '\n')
            if len(t['leaves']) > 1 and t['Dq'] is not None:
                fm.write('\t'.join(['tile', t['id'], t['id'], mod, '%s.hq_%s' % (mod, lean_name(t['id'])), ','.join(map(str, t['B'])),
                                    ','.join(map(str, t['Dq']))]) + '\n')
                fm.write('\t'.join(['cover', t['id'], t['id'], mod, '%s.cover_%s' % (mod, lean_name(t['id'])),
                                    ','.join(map(str, t['B'])), '']) + '\n')
        fm.flush()
        batch.clear()

    for ti, line in enumerate(open(tfile)):
        line = line.strip()
        if not line or line.startswith('#'):
            continue
        t = json.loads(line)
        idx = int(t.get('idx', ti))
        B0 = [int(v) for v in t['B']]
        target = [int(v) for v in t['Dq']] if 'Dq' in t else None
        if 'hint' in t:
            hint = complex(*t['hint'])
        elif target:
            hint = complex(((target[0] + target[1]) / 2 - OFF) / ONE, ((target[2] + target[3]) / 2 - OFF) / ONE)
        else:
            hint = omega
        leaves = []
        tree = G.utree(B0, spl, 0, hint, target, '', leaves)
        items = []
        for rec in leaves:
            rec.update(id=t['id'], idx=idx, cfg=list(G.cfg), W=G.W, leaf=t['id'] + (('_' + rec['path']) if rec['path'] else ''))
            X, Y = rec.pop('_X', None), rec.pop('_Y', None)
            if rec['ok']:
                rec['X'] = [[pm_json(z[0]), pm_json(z[1])] for z in X]
                rec['Y'] = [[[pm_json(z[0]), pm_json(z[1])] for z in row] for row in Y]
                items.append((rec, X, Y))
            fo.write(json.dumps(rec) + '\n')
            fo.flush()
        nok = len(items)
        complete = nok == len(leaves)
        if lean and nok:
            if complete:
                batch.append(dict(id=t['id'], B=B0, Dq=target, leaves=items, tree=tree))
            else:
                # an incomplete tile: its passing leaves still get theorems (no cover / whole-tile theorem)
                for it in items:
                    batch.append(dict(id=it[0]['leaf'], B=it[0]['B'], Dq=target, leaves=[it], tree=('leaf', it[0])))
            if sum(len(b['leaves']) for b in batch) >= per:
                flush()
        print('%s: %d leaves, %d ok%s, twin %.1f s; ok leaf tight boxes %s' % (
            t['id'], len(leaves), nok, '' if complete else ' (INCOMPLETE: no whole-tile theorem)', sum(r['twin_s'] for r in leaves),
            ' '.join('[%.4f,%.4f]x[%.4f,%.4f]' % tuple(r['tight_real']) for r in leaves if r['ok'])[:400]), flush=True)
    if lean:
        flush()
        fm.close()
        with open(outp + '.mods', 'x') as f:
            f.write(''.join(m + '\n' for m in mods))
    fo.close()

if __name__ == '__main__':
    main()
