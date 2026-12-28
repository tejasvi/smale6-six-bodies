#!/usr/bin/env python3

import json
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import q2int_v1 as Z
Q96 = 1 << 96
COUNT = {'W3': 3, 'W2P': 2, 'W2M': 2}
_P2 = {}

def imports(l):
    m = l['mod']
    return ([m, 'W3LEAF.PairMV1'] if l['chart'] == 'W2M' else [m, 'W3LEAF.PairKV2'] if l['chart'] == 'W2P' else [m, m.replace('W3R.R', 'W3R.K', 1), 'W3LEAF.TileV2']) + (['DT24.KeySubV1'] if q90(m) else []) + (['DT24.MultiKeyV1', multi(m)['mod']] if l.get('multi') else [])

def pair_tube(mod):

    if mod not in _P2:
        import pairq_v1 as G2P
        t, lo, hi = G2P.tube(mod.split('.')[-1][1:], os.environ['W2SRC'])
        _P2[mod] = (G2P, t, G2P.pf(t))
    return _P2[mod]

_F, _RD, _U = {}, {}, {}

def forms_json(cert, out, J):
    F, cp, hp = Z.forms(json.load(open(cert)))
    json.dump(dict(J=J, cp=cp, hp=hp, F=[[list(x.c), [list(v) for v in x.l], [list(v) for v in x.m], x.r] for x in F]), open(out, 'w'))

def load(mod):
    if mod not in _F:
        n = mod.split('.')[-1]
        assert n[0] == 'R', mod
        d = json.load(open(os.path.join(os.environ['W3FORMS'], n[1:] + '.json')))
        t = lambda v: (int(v[0]), int(v[1]))
        _F[mod] = (d['J'], [Z.Q2(t(x[0]), [t(v) for v in x[1]], [t(v) for v in x[2]], int(x[3])) for x in d['F']], d['cp'], d['hp'])
    return _F[mod]

def ends(F, b):
    return Z.MP[b] * (F[b].c[0] - F[b].rest()), Z.MP[b] * (F[b].c[0] + F[b].rest())

def split(F, box, dep, lim):

    pb = Z.clip(F, box)
    if pb is None:
        return ('out',)
    best = None
    for b in range(3):
        lo, hi = ends(F, b)
        w = max(1, 2 * pb[1][b])
        q = (hi - lo) / w
        if best is None or q > best[0]:
            best = (q, b)
    if best[0] <= 1 + lim or dep == 0:
        return ('leaf', F)
    b = best[1]
    k = [[Z.half(f, b, pos) for f in F] for pos in (False, True)]
    return ('node', b, split(k[0], box, dep - 1, lim), split(k[1], box, dep - 1, lim))

def leaves(t):
    return [] if t[0] == 'out' else [t[1]] if t[0] == 'leaf' else leaves(t[2]) + leaves(t[3])

def lean(t, rho):

    if t[0] == 'out':
        return '.out'
    if t[0] == 'leaf':
        return '(.leaf %d)' % rho(t[1])
    return '(.node %d %s %s)' % (t[1], lean(t[3], rho), lean(t[2], rho))

def hull(ds):

    x0, x1 = min(d[0] - d[2] for d in ds), max(d[0] + d[2] for d in ds)
    y0, y1 = min(d[1] - d[2] for d in ds), max(d[1] + d[2] for d in ds)
    c = ((x0 + x1) // 2, (y0 + y1) // 2)
    if len(ds) == 1:
        return tuple(ds[0])
    return (c[0], c[1], max(abs(d[0] - c[0]) + abs(d[1] - c[1]) + d[2] for d in ds))

def tile(mod, box):

    key = (mod, tuple(box[0]), tuple(box[1]))
    if key not in _RD:
        J, F = load(mod)[:2]
        t = split(F, box, 14, .15)
        lv = leaves(t)
        assert lv, ('the box misses the record', mod, box)
        rh = lambda G: Z.rootR(G[19], G[20])
        ds = [Z.rd_one(G, J, rh(G)) for G in lv]
        _RD[key] = (lean(t, rh), [hull([d['hF'][k] for d in ds]) for k in range(5)], hull([d['U0'] for d in ds]), hull([d['U1'] for d in ds]))
    return _RD[key]

def rd_of(l):
    return (None, [(0, 0, 0)] * 5, (0, 0, 0), dict(V=(0, 0, 0), cen=None, rad=[0, 0]))

_K = {}

def keys0(mod):
    if mod not in _K:
        d = json.load(open(os.path.join(os.environ['W2KEYS' if mod.startswith('W2R.') else 'W3KEYS'], mod.split('.')[-1][1:] + '.json')))
        t = lambda L: [None if v is None else tuple(int(x) for x in v) for v in L]
        assert d['KZ'] == 128
        _K[mod] = dict(EZd=t(d['EZd']), EZs=t(d['EZs']), EZx=t(d['EZx']), RC=d['RC'], RH=d['RH'], m=(d.get('ax', 0), d.get('ay', 0)))
    return _K[mod]

def cubT(A):

    ab = abs(A[0]) + abs(A[1])
    if ab == 0:
        return ab
    N = A[0] * A[0] + A[1] * A[1]
    t = (N / ab + ab) / 2
    return (N / t + t) / 2

def mulT(A, B):

    return (A[0] * B[0] - A[1] * B[1], A[0] * B[1] + A[1] * B[0], cubT(A) * B[2] + cubT(B) * A[2] + A[2] * B[2])

_Q90 = {}

def marks(mod):

    return keys0(mod)['m']

def q90(mod):

    if mod not in _Q90:
        from fractions import Fraction as Fr
        import ln_cellglue_gen_v2 as G2
        import ln_cellglue_gen_v5 as G5
        K, _Q90[mod] = keys0(mod), None
        if K['EZd'][1] is None and not os.environ.get('W3NOQ90') and not mod.startswith('W2R.M'):
            if mod.startswith('W2R.'):
                G, tb, F = pair_tube(mod)
                W = G.wone(F)
                u = G.zP(tb['J'], F, ((0, 0), W), 0)
            else:
                F3 = load(mod)[1][3]
                W, u = None, ((F3.c[0], F3.c[1]), F3.rest())
            U = tuple(Fr(int(x), 1 << 80) for x in (u[0][0], u[0][1], u[1]))
            y = K['EZs'][1]
            Y = tuple(Fr(int(x), 1 << 128) for x in y)
            s0, s1 = [Fr(int(K['RC'][1]) + e * int(K['RH'][1]), 1 << 96) for e in (-1, 1)]
            I = G5.invO(mulT(G2.ofReal(s0, s1), Y))
            if I is not None:
                q = mulT(mulT(U, U), I)
                z = [round(q[j] * (1 << 60)) << 68 for j in (0, 1)]
                rr = abs(q[0] - Fr(z[0], 1 << 128)) + abs(q[1] - Fr(z[1], 1 << 128)) + q[2]
                _Q90[mod] = ((z[0], z[1], -((-rr * (1 << 128)).__floor__())), W)
    return _Q90[mod]

def keys(mod):
    if mod not in _KQ:
        K = dict(keys0(mod))
        if q90(mod):
            K['EZd'] = [K['EZd'][0], q90(mod)[0]] + list(K['EZd'][2:])
        _KQ[mod] = K
    return _KQ[mod]

_KQ = {}

_MU = {}

def multi(mod):

    if mod not in _MU:
        f = os.path.join(os.environ.get('W3KEYM') or '/nonexistent', mod.split('.')[-1][1:] + '.json')
        _MU[mod] = json.load(open(f)) if os.path.exists(f) else None
    return _MU[mod]

def udisc(mod):

    from fractions import Fraction as Fr
    if mod.startswith('W2R.'):
        G, tb, F = pair_tube(mod)
        W = G.wone(F)
        u = G.zP(tb['J'], F, ((0, 0), W), 0)
    else:
        F3 = load(mod)[1][3]
        W, u = None, ((F3.c[0], F3.c[1]), F3.rest())
    return tuple(Fr(int(x), 1 << 80) for x in (u[0][0], u[0][1], u[1])), W

def q90of(U, y, s0, s1):

    from fractions import Fraction as Fr
    import ln_cellglue_gen_v2 as G2
    import ln_cellglue_gen_v5 as G5
    Y = tuple(Fr(int(x), 1 << 128) for x in y)
    I = G5.invO(mulT(G2.ofReal(s0, s1), Y))
    if I is None:
        return None
    q = mulT(mulT(U, U), I)
    z = [round(q[j] * (1 << 60)) << 68 for j in (0, 1)]
    rr = abs(q[0] - Fr(z[0], 1 << 128)) + abs(q[1] - Fr(z[1], 1 << 128)) + q[2]
    return (z[0], z[1], -((-rr * (1 << 128)).__floor__()))

def part_keys(mod, base):

    from fractions import Fraction as Fr
    U = udisc(mod)[0]
    s0, s1 = [Fr(int(base[0][1]) + e * int(base[1][1]), 1 << 96) for e in (-1, 1)]
    o = []
    for Zk in multi(mod)['Z']:
        b, X, Y, Xa, Yb, XYh, Xh = [tuple(int(v) for v in z) for z in Zk]
        o.append(([None, q90of(U, Y, s0, s1), b], [X, Y, Xa, Yb, XYh], [None, None, None, Xh]))
    return o

def part_lines(l, loc, cls, base):
    mod, M = l['mod'], multi(l['mod'])['mod']
    ty = 'UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.KeyDX.kapDX'
    ks, L = part_keys(mod, base), []
    dz = lambda z: 'none' if z is None else '(some ⟨%d, %d, %d⟩)' % z
    if mod.startswith('W2R.'):
        L.append('theorem hW_%d : W3LEAF.PairK.wB (W3LEAF.PairK.pF %s.B.T %s.ca %s.cb) %d = true := by decide +kernel' % (loc, mod, mod, mod, udisc(mod)[1]))
    for k, (d_, s_, x_) in enumerate(ks):
        if mod.startswith('W2R.'):
            L.append('noncomputable def part_%d_%d : %s := DT24.Parts.partP tile_%d %d %s.htub %s.hokf %s.hpcs hW_%d (by decide +kernel) %s.Z%d %s (by decide +kernel)' % (loc, k, ty, loc, cls, mod, mod, mod, loc, M, k, dz(d_[1])))
        else:
            L.append('noncomputable def part_%d_%d : %s := DT24.Parts.partB tile_%d %d (by decide +kernel) %s.Z%d %s (by decide +kernel)' % (loc, k, ty, loc, cls, M, k, dz(d_[1])))
    L.append('theorem hpart_%d : DT24.Parts.PartL leaf_%d [%s] := DT24.Parts.%s tile_%d %d %s.alt _ rfl' % (
        loc, loc, ', '.join('part_%d_%d.l' % (loc, k) for k in range(len(ks))), 'partL_P' if mod.startswith('W2R.') else 'partL_B', loc, cls, M))
    return L + ['']

def key_text(mod, K):

    q = q90(mod)
    if not q:
        return '%s.key' % K
    z = '(q := ⟨%d, %d, %d⟩)' % q[0]
    if mod.startswith('W2R.'):
        return '(DT24.KeySub.keyBoxP_q90 %s.B.pt %s.htub %s.hokf %s.hpcs (by decide +kernel) %s.key rfl %s %d (by decide +kernel))' % (mod, mod, mod, mod, K, z, q[1])
    return '(DT24.KeySub.keyBox_q90 (by decide +kernel) %s.key rfl %s (by decide +kernel))' % (K, z)

def utile(mod, box):
    key = (mod, tuple(box[0]), tuple(box[1]))
    if key not in _U:
        J, F = load(mod)[:2]
        t = split(F, box, 14, .15)
        lv = leaves(t)
        _U[key] = (lean(t, lambda G: 0), hull([Z.up96(G[3].c, G[3].rest()) for G in lv]), hull([Z.up96(G[4].c, G[4].rest()) for G in lv])) if lv else (lean(t, lambda G: 0), (0, 0, 0), (0, 0, 0))
    return _U[key]

def clip2(F, box):

    E = [(65536 * (F[b].c[0] - F[b].rest()), 65536 * (F[b].c[0] + F[b].rest())) for b in range(3)]
    return None if any(hi < box[0][b] - box[1][b] or box[0][b] + box[1][b] < lo for b, (lo, hi) in enumerate(E)) else E

def split2(F, box, dep, lim):

    E = clip2(F, box)
    if E is None:
        return ('out',)
    q, b = max(((hi - lo) / max(1, 2 * box[1][b]), b) for b, (lo, hi) in enumerate(E))
    if q <= 1 + lim or dep == 0:
        return ('leaf', F)
    k = [[Z.half(f, b, pos) for f in F] for pos in (False, True)]
    return ('node', b, split2(k[0], box, dep - 1, lim), split2(k[1], box, dep - 1, lim))

def pdata(mod, box):

    key = (mod, tuple(box[0]), tuple(box[1]))
    if key not in _U:
        G, t, F = pair_tube(mod)
        tr = split2(F, box, 14, .15)
        lv = leaves(tr)
        d = [[Z.up96(*G.zP(t['J'], f, ((0, 0), G.wone(f)), k)) for f in lv] for k in (0, 1)]
        _U[key] = (lean(tr, G.wone),) + (tuple(hull(x) for x in d) if lv else ((0, 0, 0), (0, 0, 0)))
    return _U[key]

def ubox(mod, box, k):
    d = (pdata(mod, box) if mod.startswith('W2R.') else utile(mod, box))[1 + k]
    return (d[0], d[1]), d[2]

def t3(v):
    return '(%d, %d, %d)' % tuple(v)

def lines(l, loc, cls, base, stree, sl, regc):

    return lines3(l, loc, cls, base, stree, sl, regc) + (part_lines(l, loc, cls, base) if l.get('multi') else [])

def lines3(l, loc, cls, base, stree, sl, regc):

    mod = l['mod']
    if l['chart'] in ('W2P', 'W2M'):
        return lines2(l, loc, cls, base, stree, sl, regc)
    J, F, cp, hp = load(mod)
    for b in range(3):
        m = (1, 1, 64)[b] << 32
        assert (cp[b] - hp[b]) * m <= base[0][b] - base[1][b] and base[0][b] + base[1][b] <= (cp[b] + hp[b]) * m, ('the base leaves the record box', mod, b)
    D, K = mod + '.D', mod.replace('W3R.R', 'W3R.K', 1)
    L = ['/-! record %d: box with three zeros %s, key lists %s -/' % (loc, mod, K),
         'theorem hbd_%d : W3LEAF.Pcs3.bdB %s CSc HSc = true := by decide +kernel' % (loc, D)]
    done = {}

    def at(b, h):
        j = sl(b)
        (C0, r0), (C1, r1) = regc(b, 0), regc(b, 1)
        tu, V0, V1 = utile(mod, b)
        if j not in done:
            done[j] = True
            L.append('theorem hu_%d_%d : W3LEAF.Tile.ckU CSB%d HSB%d %s %s %s %s.F = true := by decide +kernel' % (loc, j, j, j, t3(V0), t3(V1), tu, D))
        return ('exact W3LEAF.Tile.tinAt hL rfl rfl rfl hbox_B%d hmc %s %s %s hu_%d_%d (%d, %d) (%d, %d) %d %d mkc_0 mkc_1 sdc_B%d_0 sdc_B%d_1 (by decide +kernel) (by decide +kernel) %s hR.2.1 hR.2.2 hz' % (
            j, t3(V0), t3(V1), tu, loc, j, C0[0], C0[1], C1[0], C1[1], r0, r1, j, j, h))

    def proof(t, h, ind):
        if t[0] == 'lf':
            return [ind + at(t[1], h)]
        jb, h2 = sl(t[2]), 'h%d' % len(ind)
        out = ['%srcases UREC.TinS.inBox_split2 %d hsplit_B%d_a%d %s with %s | %s' % (ind, t[1], jb, t[1], h, h2, h2)]
        for s in (t[3], t[4]):
            p = proof(s, h2, ind + '  ')
            out += ['%s· ' % ind + p[0].lstrip()] + p[1:]
        return out
    P = proof(stree, 'hLf', '  ')
    L += ['theorem hTin_%d : ∀ P, NECK1H.Cell.cellBase CSR HSR P → InBox 96 CSc HSc P → ∀ z, (%s).Mbr P z → memU P (ucInv_LN P (z 0, z 1)) := by' % (loc, D), '  intro P hR hLf z hz'] + P
    L += ['noncomputable def tile_%d : W3LEAF.Tile.TileK %s CSR HSR memU :=' % (loc, D),
          '  ⟨%s.ok, rfl, CSc, HSc, hbd_%d, fun P hP => (hIn2 P hP).2, hTin_%d, hUuniq⟩' % (mod, loc, loc),
          'noncomputable def leaf_%d : UREC.LeafWZ 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) := tile_%d.leaf %d' % (loc, loc, cls),
          'noncomputable def lfx_%d : UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.KeyDX.kapDX := tile_%d.dx %d %s (by decide +kernel)' % (loc, loc, cls, key_text(mod, K)), '']
    return L

def lines2(l, loc, cls, base, stree, sl, regc):

    mod = l['mod']
    t = pair_tube(mod)[1]
    K, mk = keys(mod), l['chart'] == 'W2M'
    for b in range(3):
        assert K['RC'][b] - K['RH'][b] <= base[0][b] - base[1][b] and base[0][b] + base[1][b] <= K['RC'][b] + K['RH'][b], ('the base leaves the pair box', mod, b)
    L = ['/-! record %d: pair box %s -/' % (loc, mod),
         'theorem hinK_%d : NECK1H.Cell.boxInB CSc HSc %s.RC %s.RH = true := by decide +kernel' % (loc, mod, mod),
         'theorem hbx_%d : ∀ P, InBox 96 CSc HSc P → %s.B.box (QXC1.NP.WB.rhoW P) := fun P h => %s.hbox (NECK1H.Cell.inBox_mono hinK_%d h)' % (loc, mod, mod, loc)]
    done = {}

    def at(b, h):
        j = sl(b)
        (C0, r0), (C1, r1) = regc(b, 0), regc(b, 1)
        tu, V0, V1 = pdata(mod, b)
        if j not in done:
            done[j] = True
            L.append('theorem hu_%d_%d : W3LEAF.PairK.ckUQ %d CSB%d HSB%d %s %s %s (W3LEAF.PairK.pF %s.B.T %s.ca %s.cb) = true := by decide +kernel' % (loc, j, t['J'], j, j, t3(V0), t3(V1), tu, mod, mod, mod))
        return (('exact W3LEAF.PairK.' + ('tinAtM %s.B.pt' if mk else 'tinAtQ %s.B') + ' %s.htub %s.hokf %s.hpcs hL rfl rfl rfl hbox_B%d hmc %s %s %s hu_%d_%d (%d, %d) (%d, %d) %d %d mkc_0 mkc_1 sdc_B%d_0 sdc_B%d_1 (by decide +kernel) (by decide +kernel) %s (%s.B.inQT _ (hbx_%d P hLf)) hR.2.1 hR.2.2 hz') % (
            mod, mod, mod, mod, j, t3(V0), t3(V1), tu, loc, j, C0[0], C0[1], C1[0], C1[1], r0, r1, j, j, h, mod, loc))

    def proof(t_, h, ind):
        if t_[0] == 'lf':
            return [ind + at(t_[1], h)]
        jb, h2 = sl(t_[2]), 'h%d' % len(ind)
        out = ['%srcases UREC.TinS.inBox_split2 %d hsplit_B%d_a%d %s with %s | %s' % (ind, t_[1], jb, t_[1], h, h2, h2)]
        for s_ in (t_[3], t_[4]):
            p = proof(s_, h2, ind + '  ')
            out += ['%s· ' % ind + p[0].lstrip()] + p[1:]
        return out
    P_ = proof(stree, 'hLf', '  ')
    L += ['theorem hTin_%d : ∀ P, NECK1H.Cell.cellBase CSR HSR P → InBox 96 CSc HSc P → ∀ z, W3LEAF.Pcs2.PairMemW %s.B.pt (QXC1.NP.WB.rhoW P) z → memU P (ucInv_LN P (z 0, z 1)) := by' % (loc, mod), '  intro P hR hLf z hz'] + P_
    L += ['noncomputable def tile_%d : W3LEAF.PairK.Tile%s %s.B CSR HSR memU :=' % (loc, 'M' if mk else 'P', mod), '  ⟨CSc, HSc, hbx_%d, fun P hP => (hIn2 P hP).2, hTin_%d, hUuniq⟩' % (loc, loc),
          'noncomputable def leaf_%d : UREC.LeafWZ 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) := tile_%d.leaf %d' % (loc, loc, cls),
          'noncomputable def lfx_%d : UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.KeyDX.kapDX := tile_%d.dx %d %s hinK_%d' % (loc, loc, cls, key_text(mod, mod), loc), '']
    if mk:
        L.insert(-1, 'theorem crt_%d : D3X0.CertL leaf_%d 2 %d %d := tile_%d.cert_le %d (by decide) (by decide)' % ((loc, loc) + tuple(l['w2m']) + (loc, cls)))
    return L

if __name__ == '__main__':
    assert sys.argv[1] == 'forms'
    forms_json(sys.argv[2], sys.argv[3], int(sys.argv[4]))
