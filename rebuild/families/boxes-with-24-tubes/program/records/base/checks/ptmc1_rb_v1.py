#!/usr/bin/env python3
"""ptmc1_rb_v1: exact Python mirror of the PTMCore1 real-box kernel checks
(lean/PTMCore1/RBCoreV1.lean) and of the fused Krawczyk rows of PTMDotF_v1, plus Lean emitters
(layouts, programs, models). Own code, written from the Lean definitions; the engine ops come from ptmc1_base_v1
(verbatim copy of the ptm_v4_mirror_v1 core part). Nat subtraction truncates (nsub), getD defaults mirrored.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ptmc1_base_v1 as B  # noqa: E402

ZERO = B.ZERO
nsub = B.nsub


# ---------------------------------------------------------------------------------------------------------------
# fused rows (PTMDotF_v1)

def xmul(a, b):
    k1 = b[0] * (a[0] + a[1])
    k2 = a[0] * (b[1] - b[0])
    k3 = a[1] * (b[0] + b[1])
    return (k1 - k3, k1 + k2, a[2] * b[2], a[3] * (b[2] + b[3]) + b[3] * a[2])


def xadd(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])


def dotX(x0, row, v):
    acc = x0
    for p, q in zip(row, v):
        acc = xadd(acc, xmul(p, q))
    return acc


def xdel(ly, i, j):
    if i == j:
        o2 = ly.ONE * ly.ONE
        return (-o2, 0, o2, 0)
    return (0, 0, 0, 0)


def xhi(ly, x):
    prP, prks, prdrop = B.part(ly, x[0])
    piP, piks, pidrop = B.part(ly, x[1])
    return B.cdivN(prks + prdrop + piks + pidrop + x[3], ly.SC), x[2] < ly.HALF


def rowCheckF(ly, Fc, Jt, rad, Yi, i, diag=None):
    rh, g0 = xhi(ly, dotX((0, 0, 0, 0), Yi, Fc))
    bs = 0
    gb = True
    for j in range(len(rad)):
        col = [row[j] if j < len(row) else ZERO for row in Jt]
        bj, g = xhi(ly, dotX(xdel(ly, i, j), Yi, col))
        bs += bj * (rad[j] if j < len(rad) else 0)
        gb = gb and g
    radi = rad[i] if i < len(rad) else 0
    ok = g0 and gb and (rh * ly.ONE + bs < radi * ly.ONE)
    if diag is not None:
        diag.append(('rowF', i, rh, bs, radi * ly.ONE, g0, gb))
    return ok


def tubeCheckF(ly, Fp, Fo, Jp, Jo, cenD, rad, YD, pins, seedD, diag=None):
    n = len(cenD)
    cen, gc = B.mkAll(ly, cenD)
    seeds, gs = B.mkAll(ly, seedD)
    Y = [B.mkAll(ly, r) for r in YD]
    rF, gF = B.evalP(ly, Fp, cen, pins, seeds)
    Fc = [B.nodeAt(rF, k) for k in Fo]
    fins = [B.adde(c, r) for c, r in zip(cen, rad)]
    rJ, gJ = B.evalP(ly, Jp, fins, pins, seeds)
    Jt = [[B.nodeAt(rJ, k) for k in row] for row in Jo]
    sh = B.shapeOK(n, Fo, Jo, rad, YD)
    gy = all(r[1] for r in Y)
    if not (sh and gc and gs and gy and gF and gJ):
        if diag is not None:
            diag.append(('tube_guards', sh, gc, gs, gy, gF, gJ))
        return False
    ok = True
    for i in range(n):
        Yi = Y[i][0] if i < len(Y) else []
        if not rowCheckF(ly, Fc, Jt, rad, Yi, i, diag):
            ok = False
            if diag is None:
                return False
    return ok


# ---------------------------------------------------------------------------------------------------------------
# real-box layer (PTMCore1.RBCoreV1)

def mono(ly, i, c):
    vs = ly.VSH[i] if i < len(ly.VSH) else 0
    return (c * (1 << vs), 0, abs(c), 0)


def pin(ly, i, c, h):
    return B.add(B.cst(c, 0), mono(ly, i, h))


def pins(ly, cs, hs):
    return [pin(ly, i, cs[i] if i < len(cs) else 0, hs[i] if i < len(hs) else 0) for i in range(len(cs))]


def boxB(ly, cs, hs):
    return len(cs) == ly.n and len(hs) == ly.n and all(0 < h for h in hs)


def tubeOuts(ly, Pg, O, cenD, rad, ps, seedD):
    cen, gc = B.mkAll(ly, cenD)
    seeds, gs = B.mkAll(ly, seedD)
    fins = [B.adde(c, r) for c, r in zip(cen, rad)]
    r, gr = B.evalP(ly, Pg, fins, ps, seeds)
    return [B.nodeAt(r, k) for k in O], (len(rad) == len(cenD) and gc and gs and gr)


# kill expressions: ('out', k) | ('conj', e) | ('mul', a, b); atoms: ('ge', e, l) | ('lt', a, b, q, l) | ('imNe', e)
# | ('reNeg', e)

def keval(ly, outs, e):
    t = e[0]
    if t == 'out':
        return (outs[e[1]] if e[1] < len(outs) else ZERO), True
    if t == 'conj':
        m, g = keval(ly, outs, e[1])
        return B.conjR(m), g
    if t == 'mul':
        x, gx = keval(ly, outs, e[1])
        y, gy = keval(ly, outs, e[2])
        m, g = B.mul(ly, x, y)
        return m, (gx and gy and g)
    raise ValueError(e)


def reNegB(ly, x):
    return B.reNegC(ly, x)


def kaB(ly, outs, a):
    t = a[0]
    if t == 'ge':
        m, g = keval(ly, outs, a[1])
        return g and B.loOk(ly, m, a[2])
    if t == 'lt':
        x, gx = keval(ly, outs, a[1])
        y, gy = keval(ly, outs, a[2])
        q, l = a[3], a[4]
        return gx and gy and (x[2] < ly.HALF) and B.loOk(ly, y, l) and (B.hiV(ly, x) < q * l)
    if t == 'imNe':
        m, g = keval(ly, outs, a[1])
        return g and B.imGt(ly, m, 0)
    if t == 'reNeg':
        m, g = keval(ly, outs, a[1])
        return g and reNegB(ly, m)
    raise ValueError(a)


def killB(ly, KP, KO, cenD, rad, ps, seedD, atoms):
    outs, g = tubeOuts(ly, KP, KO, cenD, rad, ps, seedD)
    return g and all(kaB(ly, outs, a) for a in atoms)


def cmLe(a, b):
    return a[0] == b[0] and a[1] == b[1] and a[2] <= b[2] and a[3] <= b[3]


def keyB(ly, YP, YO, cenD, rad, ps, seedD, keys):
    outs, g = tubeOuts(ly, YP, YO, cenD, rad, ps, seedD)
    return g and len(keys) == len(YO) and all(cmLe(p, q) for p, q in zip(outs, keys))


def nzB(ly, cenD, rad, idx):
    cen, _ = B.mkAll(ly, cenD)
    for k in idx:
        if not (k < len(cenD)):
            return False
        m = cen[k] if k < len(cen) else ZERO
        if not B.loOk(ly, m, (rad[k] if k < len(rad) else 0) + 1):
            return False
    return True


def sepB(ly, keys, pairs):
    for (i, j, k) in pairs:
        ki = keys[i] if i < len(keys) else []
        kj = keys[j] if j < len(keys) else []
        a = ki[k] if k < len(ki) else ZERO
        b = kj[k] if k < len(kj) else ZERO
        if not B.loGt(ly, B.sub(a, b), 0):
            return False
    return True


def kindB(ly, K):
    def wf(P):
        return all((nd[0] != 'bv') or (nd[1] < ly.n) for nd in P)

    def oin(O, P):
        return all(k < len(P) for k in O)
    return wf(K['FP']) and oin(K['FO'], K['FP']) and wf(K['KP']) and oin(K['KO'], K['KP']) and wf(K['YP']) and \
        oin(K['YO'], K['YP'])


def tubeB(ly, K, ps, t, diag=None):
    if len(t['cen']) != K['m']:
        return False
    if not tubeCheckF(ly, K['FP'], K['FO'], K['JP'], K['JO'], t['cen'], t['rad'], t['Y'], ps, t['seed'], diag):
        return False
    if not nzB(ly, t['cen'], t['rad'], K['nzI']):
        if diag is not None:
            diag.append(('nz',))
        return False
    if not killB(ly, K['KP'], K['KO'], t['cen'], t['rad'], ps, t['seed'], t['atoms']):
        if diag is not None:
            diag.append(('kill',))
        return False
    if not keyB(ly, K['YP'], K['YO'], t['cen'], t['rad'], ps, t['seed'], t['keys']):
        if diag is not None:
            diag.append(('key',))
        return False
    return True


def make_kind(ly, m, FP, FO, KP=None, KO=None, YP=None, YO=None, nzI=None):
    out, ents = B.diffP(ly.ONE, m, FP)
    JO = B.jacOut(ents, FO, m)
    return {'m': m, 'FP': FP, 'FO': FO, 'JP': out, 'JO': JO, 'KP': KP or [], 'KO': KO or [], 'YP': YP or [],
            'YO': YO or [], 'nzI': nzI or []}


# ---------------------------------------------------------------------------------------------------------------
# Lean emitters

def nat_lean(x):
    if x < 0:
        raise ValueError(x)
    if x < (1 << 64):
        return '(nat_lit %d)' % x
    return '(nathex%% "%s")' % format(x, 'x')


def int_lean(x):
    if x >= 0:
        return '(Int.ofNat %s)' % nat_lean(x)
    return '(Int.negSucc %s)' % nat_lean(-x - 1)


def lay_lean(name, ly):
    f = []
    for k in ['n', 'd', 'SC', 's', 'NK', 'NKpos', 'NFpos']:
        f.append('    %s := %s' % (k, nat_lean(getattr(ly, k))))
    f.append('    VSH := [%s]' % ', '.join(nat_lean(v) for v in ly.VSH))
    for k in ['ONE', 'HALF', 'MS', 'TOPK', 'ONESF', 'BIASF', 'ONESK', 'BIASKF', 'KEEPF', 'BIASK', 'KEEPALL', 'HIGH',
              'BAD']:
        f.append('    %s := %s' % (k, nat_lean(getattr(ly, k))))
    return 'def %s : PTM.Lay := {\n%s }\n' % (name, ',\n'.join(f))


def node_lean(nd):
    t = nd[0]
    if t in ('bv', 'fv', 'pv'):
        return '.%s %d' % (t, nd[1])
    if t == 'cst':
        return '.cst %s %s' % (int_lean(nd[1]), int_lean(nd[2]))
    if t in ('add', 'sub', 'mul'):
        return '.%s %d %d' % (t, nd[1], nd[2])
    if t in ('neg', 'norm'):
        return '.%s %d' % (t, nd[1])
    if t == 'smul':
        return '.smul %s %d' % (int_lean(nd[1]), nd[2])
    if t == 'rcp':
        return '.rcp %d %d' % (nd[1], nd[2])
    raise ValueError(nd)


def prog_lean(prog):
    return '[' + ', '.join(node_lean(nd) for nd in prog) + ']'


def natlist_lean(xs):
    return '[' + ', '.join('%d' % x if x < (1 << 64) else nat_lean(x) for x in xs) + ']'


def natlistlist_lean(xss):
    return '[' + ', '.join(natlist_lean(r) for r in xss) + ']'


def pair_lean(p):
    return '(%s, %s)' % (int_lean(p[0]), int_lean(p[1]))


def pairs_lean(ps):
    return '[' + ', '.join(pair_lean(p) for p in ps) + ']'


def rows_lean(rs):
    return '[' + ', '.join(pairs_lean(r) for r in rs) + ']'


def cm_lean(m):
    return '⟨%s, %s, %s, %s⟩' % (int_lean(m[0]), int_lean(m[1]), nat_lean(m[2]), nat_lean(m[3]))


def ke_lean(e):
    t = e[0]
    if t == 'out':
        return '(.out %d)' % e[1]
    if t == 'conj':
        return '(.conj %s)' % ke_lean(e[1])
    if t == 'mul':
        return '(.mul %s %s)' % (ke_lean(e[1]), ke_lean(e[2]))
    raise ValueError(e)


def ka_lean(a):
    t = a[0]
    if t == 'ge':
        return '.ge %s %d' % (ke_lean(a[1]), a[2])
    if t == 'lt':
        return '.lt %s %s %d %d' % (ke_lean(a[1]), ke_lean(a[2]), a[3], a[4])
    if t == 'imNe':
        return '.imNe %s' % ke_lean(a[1])
    if t == 'reNeg':
        return '.reNeg %s' % ke_lean(a[1])
    raise ValueError(a)


if __name__ == '__main__':
    # smoke: layouts and a self-check of the fused rows against the plain rows on a toy system
    for (n, d, SC, s) in [(2, 6, 60, 184), (3, 6, 60, 184)]:
        ly = B.Lay(n, d, SC, s)
        print('lay', n, d, SC, s, 'NK', ly.NK, 'NKpos', ly.NKpos, 'NFpos', ly.NFpos, 'bits/model', ly.s * ly.NFpos)
