import heapq
import json
import multiprocessing as MPR
import os
import sys
import time
_a = list(sys.argv)
os.environ.setdefault('PP_MD3', '4'); os.environ.setdefault('PP_NODES', '10'); os.environ.setdefault('DS_CD', '10')
os.environ.pop('DS_STARTS', None)
G0 = '@ROOT@/'
sys.path.insert(0, G0 + 'p21/py')
import pmfast_v1 as PMF
_inst = PMF.install


def _install(T_, R_, E_, check=False):
    names = ((T_, 'cmulC'), (T_, 'cmulS'), (T_, 'n1'), (T_, 'mkTM'), (T_, 'digits'), (R_, 'presT'), (R_, 'c0'), (E_, 'c0'))
    old = [getattr(m, k) for m, k in names]
    st = _inst(T_, R_, E_, check)
    new = [getattr(m, k) for m, k in names]

    def pick(f, g):
        return lambda K, *a: f(K, *a) if K.L.w % 64 == 0 else g(K, *a)
    for (m, k), f, g in zip(names, new, old):
        setattr(m, k, pick(f, g))
    return st


PMF.install = _install
HZ = {'__name__': 'hz'}
os.environ['DX_RMAX'] = '1e60'
os.environ.setdefault('DX_NSEG', '24')
HX = {'__name__': 'hx'}
sys.argv = ['x', 'none', 'none']
_x = open(G0 + 'p09/py/ds_dx_exact_v8.py').read()
exec(compile(_x[:_x.index("\nAV=AVw")], 'ds_dx_exact_v8', 'exec'), HX)
sys.argv = ['x', 'none', 'none']
_h = open(G0 + 'p31/creg/py/hz_search_v1.py').read()
exec(compile(_h[:_h.index("\ndef z1leaf(")], 'hz_search_v1', 'exec'), HZ)
sys.argv = [sys.argv[0], 'x', 'x', 'x', '0', '0', '0', '0']
sys.path.insert(0, G0 + 'p09/py')
import ds_face_leaf2_v1 as L2
import ds_fac_sup_v6 as FS
sys.argv = _a
import numpy as np
sys.path[:0] = [G0 + 'p23/k1h6/py']
_b = list(sys.argv); sys.argv = [sys.argv[0]]
sys.argv = ['x', 'x', 'x', '0', '0', 'NONE']; os.environ.setdefault('DI', '5')
import full_lift_v26 as FL9
import eleaf_v9 as EL9
if os.environ.get('ZDF', '1') == '1':
    sys.path.insert(0, G0 + 'p36/lightC/more'); import mixtm4_fast_v3 as MF_
    MF_.install()
if os.environ.get('GRF', '1') == '1':
    sys.path.insert(0, G0 + 'p01/ph/py'); import gradefast_bw_v1 as GF_
    GF_.on()
sys.argv = _b
D9 = EL9.D
FL9.set_prog('std')


class OBox(D9.Box):
    @classmethod
    def of(cls, K, e, bx, sgn):
        D9.setw(WNOW[0])
        e9 = [T.ccast(K, D9.K, z) for z in e[:9]]
        f = cls.__new__(cls)
        f.__dict__.update(path=[], sgn=sgn, up=0, rel=[], e9=e9, rec=None, md=(1, 1), lim=0, kind=None, why='', sc=0., share=None, ax=None, e14=None, bx=bx)
        mt = D9.G.try_m(D9.K, D9.O, e9, [], sgn)
        if mt:
            f.kind = 'm'; f.tx = '.a (%s)' % mt; f.sc = 100.; return f
        rg = D9.SZ.regs(D9.K, D9.O, e9)
        if rg is None:
            f.why = 'registers'; return f
        f.e14, f.rtx = e9 + rg[0], rg[1]
        f.core(D9.JS, False)

        def again(md):
            f.kind = None; f.why = ''; f.ax = None; f.sc = 0.; f.share = None
            for q in ('fs', 'l1', 'tl', 'wd'):
                f.__dict__.pop(q, None)
            f.core(D9.JS, True)
        f.more(again)
        return f


def one9(K, e, bx, sgn):
    b = OBox.of(K, e, bx, sgn)
    if b.kind:
        return 'Sum.inr (.dz (%s))' % b.tx, 'ms' if b.kind == 'm' else 'dz', None
    o, oc = FL9.ZZ.P4, FL9.ZZ._pc
    try:
        FL9.ZZ.P4, FL9.ZZ._pc = FL9.PROGS['lstd']; x = XBox.of(K, e, bx, sgn)
    finally:
        FL9.ZZ.P4, FL9.ZZ._pc = o, oc
    if x.kind:
        return ('Sum.inl %s' % x.tx if x.kind == 'z' else 'Sum.inr (.dz (%s))' % x.tx), 'mx', None
    sh = b.share
    if x.share is not None:
        sh = x.share if sh is None or x.at1 else (np.asarray(sh, float) + np.asarray(x.share, float)) / 2
    return None, '%s / %s' % (str(b.why)[:40], str(x.why)[:50]), sh


class XBox(EL9.EBox):
    only = False

    @classmethod
    def of(cls, K, e, bx, sgn):
        D9.setw(WNOW[0])
        e9 = [T.ccast(K, D9.K, z) for z in e[:9]]
        f = cls.__new__(cls)
        f.__dict__.update(path=[], sgn=sgn, up=0, rel=[], e9=e9, rec=None, md=(1, 1), lim=0, kind=None, why='', sc=0., share=None, ax=None, e14=None, bx=bx)
        rg = D9.SZ.regs(D9.K, D9.O, e9)
        if rg is None:
            f.why = 'registers'; return f
        f.e14, f.rtx = e9 + rg[0], rg[1]
        f.core(D9.JS, False)

        def again(md):
            f.kind = None; f.why = ''; f.sc = 0.
            for q in ('fs', 'l1', 'tl', 'wd'):
                f.__dict__.pop(q, None)
            f.core(D9.JS, True)
        f.more(again)
        return f


class NBox(XBox):
    def core(s, js, again):
        sgn = s.sgn; E = EL9; D = D9
        if not again:
            v = {i: E.SZ.cen(D.K, z) for i, z in enumerate(s.e14)}; E.EL.run_pt(E.SZ.steps(sgn)[:21], v); s.fm = E.Z.P4.choose({n: v[i] for i, n in enumerate(E.Z.P4.C0 + E.Z.P4.BASE)})
        pg = s.pg = E.Z.prog(sgn, s.fm + s.md, (0, 0) if s.md[0] else (D.KX[D._W[0]],) * 2); E._safe(type(pg)); n0 = pg.N0
        a0 = E.SZ.cen(D.K, s.e14[9]); c0 = 1 if complex(a0).real > 0 else -1; rows = {}; s.open = []; s.rows = {}; s.cov = []; s.reach = {}; s.npre = 1
        al = [(j, sg) for j, sg, _ in pg.RWS]; nl = [q for q in al if q[0]]; todo = set(nl); base = {q: 6 for q in al}

        def go(pvs):
            st = list(pg.st)
            for i, (j, sg, d) in enumerate(pg.RWS):
                st += E.etail(j, sg, d, n0 + E.NT * i, pvs[(j, sg)], c0)
            return s.run(st)

        def tryrows(pvs, td):
            for i, (j, sg, d) in enumerate(pg.RWS):
                if (j, sg) not in td:
                    continue
                n = n0 + E.NT * i; S_ = (4, 5, 6)
                R_ = E.ERow(j, 0, [s.W(n + q) for q in (7, 9, 10)] + [s.W(n + q) for q in (12, 13, 14, 15)], s.W(n + 16), s.W(n + 17), [s.W(n + q) for q in S_], 3 * E.uB(s.W(E.TH)) * E.uB(s.W(d['FS'])) * E.uB(s.W(n + 11)), E.uB(s.W(E.H_)), E.uB(s.W(n + 1)), None)
                c, a = R_.cover()
                if c:
                    rows[(j, sg)] = (pvs[(j, sg)], c)
                else:
                    s.reach[(j, sg)] = max(a, s.reach.get((j, sg), 0.))
        if go(base) is None:
            s.ewhy(); return
        for k in pg.UE:
            if E.SZ.lB(s.W(k)) <= 0:
                s.why = 'slot %s holds 0' % s.pg.name(k); s.fs = k; s.sc = None; return
        s.vals = {(j, sg): [s.val(n0 + E.NT * i + q) for q in (3, 4, 5, 6)] for i, (j, sg, d) in enumerate(pg.RWS) if j}
        tryrows(base, todo); todo -= set(rows); cand = {}
        for q in todo:
            o = []
            for p, x in enumerate(s.vals[q]):
                with np.errstate(all='ignore'):
                    w = np.abs(x / x[62] - 1).max() if abs(x[62]) > 0 else 9.
                if np.isfinite(w) and w < .9:
                    o.append((w, 7 + p))
            cand[q] = [p for _, p in sorted(o)]
        for rnd in range(4):
            if not todo:
                break
            pvs = dict(base); pvs.update({q: (cand[q][rnd] if q in todo and len(cand[q]) > rnd else rows[q][0] if q in rows else 6) for q in nl})
            if all(pvs[q] == 6 for q in todo):
                break
            if go(pvs) is None:
                continue
            tryrows(pvs, {q for q in todo if pvs[q] != 6}); todo -= set(rows)
        if todo:
            s.why = 'N ' + ' '.join('%d%+d@%.2g' % (q + (s.reach.get(q, 0.),)) for q in sorted(todo)); s.sc = 30.; s.share = np.array([.34, .33, .33]); return
        fin = dict(base); fin.update({q: rows[q][0] for q in nl})
        if go(fin) is None:
            s.ewhy(); return
        rows.clear(); tryrows(fin, set(nl))
        if len(rows) < 4:
            s.why = 'N last run'; s.sc = 45.; s.share = np.array([.34, .33, .33]); return
        for q in al:
            if not q[0]:
                rows[q] = (6, ([], (1, 0)))
        return s.fin_(rows, c0, sgn)

    def flip(s, key):
        e = list(s.e9)
        if key & 4:
            e[2] = EL9.T.cneg(e[2])
        if key & 1:
            e[3] = EL9.T.cneg(e[3])
        rg = EL9.SZ.regs(D9.K, D9.O, e)
        if rg is None:
            return None
        f = NBox.__new__(NBox); pc, h = s.bx
        f.__dict__.update(path=s.path, sgn=s.sgn, up=s.up, rel=s.rel, e9=e, rec=s.rec, md=(1, 1), flipd=True, kind=None, why='', sc=0., share=None, ax=None, e14=e + rg[0], rtx=rg[1])
        f.bx = (pc[:2] + [-pc[2]], h[:2] + [-h[2]]) if key & 4 else s.bx
        f.core(D9.JS, False)
        return f.runtext() if f.kind == 'z' else None


T = L2.T
import numpy as np
FP, ST, RA, C, T, FF = L2.FP, L2.ST, L2.RA, L2.C, L2.T, L2.F
PP, F, CD, ONE = FS.PP, FS.F, FS.CD, 2 ** 64
NMAX, QB = 5, 24
WNOW = [192]
K5 = HZ['G'].kits(64, 192)[5]
O5 = HZ['G'].C.rops(K5)


class ParentW(F.Parent):
    def __init__(self, r):
        W = int(r['kit']['W']); self.W = W
        self.Ks = [F.T.mk_kit(g, 64, W) for g in range(13)]
        Ks = self.Ks; ints = F.ints
        self.pc, self.h = ints(r['box']['pc']), ints(r['box']['h'])
        o = r['orders']
        X, _ = F.C.newton(Ks, 3, 6, o['cdeg'], o['ydeg'], self.pc, self.h, [tuple(ints(w)) for w in r['seed']['x0']], [[tuple(ints(w)) for w in rr] for rr in r['seed']['Y0']], F.PP.prR, F.PP.ouR)
        self.D = [(F.T.digits(Ks[8], x[0]), F.T.digits(Ks[8], x[1])) for x in X]
        self.xR = F.E.xR(Ks[12], Ks[8], X)
        self.rad = ints(r['radii']['rR']) + ints(r['radii']['rI'])


def setw_all(W):
    global K5, O5
    if WNOW[0] != W:
        WNOW[0] = W; K5 = HZ['G'].kits(64, W)[5]; O5 = HZ['G'].C.rops(K5)
ORDER = (_a[9] if len(_a) > 9 else 't1,ms,mx,sn').split(',')


class Stop(Exception):
    pass


def _load_size():
    av = list(sys.argv); sys.argv = ['x']; m = {'__name__': 'sz_c1'}; exec(compile(open('@ROOT@/p31/creg/py/sz_size_c1.py').read(), 'sz_size_c1', 'exec'), m); sys.argv = av; return m['S']


SZL = _load_size()


def _load_ea():
    av, sp = list(sys.argv), list(sys.path); os.environ.setdefault('MAXOPEN', '1'); sys.path.insert(0, os.environ.get('EA_TWIN', G0 + 'p04/x1/ea')); sys.argv = ['x']
    import ea_twin_v11 as E10
    sys.argv, sys.path[:] = av, sp
    return E10


EA = _load_ea()


def _load_eb():
    av, sp = list(sys.argv), list(sys.path); os.environ.setdefault('EA_TWIN', G0 + 'p04/x1/ea'); os.environ.setdefault('PROGJSON2', G0 + 'p17/szb/prog_PrgV2.json'); sys.path.insert(0, os.environ['EA_TWIN']); sys.path.insert(0, G0 + 'p17/szb/tw'); sys.argv = ['x']
    import eb_twin_v2 as EB_
    sys.argv, sys.path[:] = av, sp
    return EB_


EB = _load_eb() if 'eb' in (_a[9] if len(_a) > 9 else '').split(',') else None


def _load_ed():
    import importlib.util
    os.environ.setdefault('EA_TWIN', G0 + 'p04/x1/ea'); os.environ.setdefault('PROGJSON3', G0 + 'p17/szb/ec/prog_PrgV3.json'); av, sp = list(sys.argv), list(sys.path); sys.path.insert(0, os.environ['EA_TWIN']); sys.path.insert(0, G0 + 'p17/szb/tw'); sys.argv = ['x']
    q = importlib.util.spec_from_file_location('ec_twin_v1', G0 + 'p17/szb/tw/ec_twin_v1.py'); m = importlib.util.module_from_spec(q); q.loader.exec_module(m); sys.argv, sys.path[:] = av, sp
    return m


ED = _load_ed() if any('ed' in x.split(':')[0].split(',') for x in [(_a[9] if len(_a) > 9 else '')] + os.environ.get('DS_PORT', '').split(';')) else None


def _load_ec():
    import importlib.util
    os.environ.setdefault('EA_TWIN', G0 + 'p04/x1/ea')
    av, sp, old = list(sys.argv), list(sys.path), os.environ.get('PROGJSON2'); os.environ['PROGJSON2'] = os.environ.get('PROGJSON2C', G0 + 'p31/deliver/det/prog_PrgV2c.json'); sys.path.insert(0, os.environ['EA_TWIN']); sys.path.insert(0, G0 + 'p17/szb/tw'); sys.argv = ['x']
    q = importlib.util.spec_from_file_location('eb_twin_v2c', G0 + 'p17/szb/tw/eb_twin_v2.py'); m = importlib.util.module_from_spec(q); q.loader.exec_module(m); sys.argv, sys.path[:] = av, sp; os.environ['PROGJSON2'] = old or G0 + 'p17/szb/prog_PrgV2.json'
    return m


EC = _load_ec() if 'ec' in (_a[9] if len(_a) > 9 else '').split(',') else None
if EC is not None and os.environ.get('EC_SEG'): EC.label.__defaults__ = (int(os.environ['EC_SEG']),)


def ctr(K, z):
    h = FF.hull_data(K, z)
    return complex(h[0] / 2. ** h[2], h[1] / 2. ** h[2])


def b_model(K, O, parts, n, r, Ev):
    Cm, tv, kN, kD = parts
    cC = list(tv)
    for _ in range(n):
        cC = [O.add(tv[a], ST.sum6(O, lambda b: O.mul(Cm[a][b], cC[b]))) for a in range(6)]
    Wb = [T.caddErr(cC[b], r[b], r[b]) for b in range(6)]

    def slopeSum(g):
        return O.add(ST.oT(ST.gd(g, 0, None)), ST.sum6(O, lambda b: O.mul(ST.oT(ST.gd(g, b + 1, None)), Wb[b])))

    SN, SD = slopeSum(kN[2]), slopeSum(kD[2])
    return O.add(O.add(O.mul(SN, FP.E.cnj(kD[1])), O.mul(kN[1], FP.E.cnj(SD))), O.mul(O.sub(ST.gd(Ev, 2, T.czero), O.cst(1, 0)), O.mul(SN, FP.E.cnj(SD))))


def re_data(e9, sgn, info):
    G5 = HZ
    ex = G5['regs1'](K5, O5, e9)
    if ex is None:
        info['why'] = 'registers'; return None
    e14 = list(e9) + ex
    ref = {i: G5['cen'](K5, z) for i, z in enumerate(e14)}
    P7, P9, EL, GR, KC, TW, KG3, EM, LW = (G5[x] for x in ('P7', 'P9', 'EL', 'GR', 'KC', 'TW', 'KG3', 'EM', 'LW'))
    try:
        v = dict(ref)
        EL.run_pt(G5['steps'](sgn)[:21], v)
        vb = lambda q: v[P7.C0.index(q)] if q in P7.C0 else v[14 + P7.BASE.index(q)]
        md = P9.choose({n: vb(n) for n in ('r2', 'r3', 'a22', 'x2', 'x3', 'y2', 'y3', 'e3', 'f3', 'd12', 'd13', 'd23')})
    except Exception as x:
        info['why'] = 'centre %r' % x; return None
    for tl, ks in (((1, 0), (0, 0)), ((1, 1), (0, 0)), ((0, 0), (40, 40))):
        mode = tuple(md) + tl
        st = G5['stepsR'](sgn, mode, ks)
        rf = dict(ref)
        try:
            EL.run_pt(st, rf)
            gr = GR.grade_lean(st, 14, rf, ix={i: 0 for i in range(14)})
            kins, regof = KC.compile_prog(gr['gsteps'], 14)
            rgs, f, _ff = TW.run_kins(K5, O5, list(e14), [tuple(x) for x in kins])
        except Exception as x:
            f = False; info['exc'] = repr(x)
        if not f:
            info['why'] = 'flag'; continue
        exl = gr['exlist']
        ROWR = G5['ROWR']
        hds = {k: KG3.hd_of(K5, O5, rgs, regof, k) for k in ROWR}
        cb = {k: G5['rcb'](K5, exl[k] if k < len(exl) else 0, hds[k]) for k in ROWR}
        Lf, mf = G5['LFN'][mode[0]], G5['MFN'][mode[1]]
        if any(G5['lB'](cb[k]) <= 0 for k in (G5['IU'][Lf], G5['IVN'].get(mf, G5['IU'][Lf]), 176)):
            info['why'] = 'slot holds 0'; continue
        q = cb[35]
        sl, sh = EM.sqrt_lo(q[0] - 1), EM.sqrt_hi(q[1] - 1)
        if not EM.s_ok(q, sl, sh):
            info['why'] = 's bounds'; return None
        rX = cb[36]
        lab = [int(x) for x in LW.lawLbl(rX, EM.ryof(rX, sl, sh), LW.uMix1(sl, sh), sl, sh)]
        if [x for x in lab if x != 18 and x not in G5['NEVER']]:
            info['why'] = 'law leaves %s' % lab; return None
        off = all(cb[k][2] > 0 or cb[k][3] < 0 for k in (194, 196))
        gt = lambda k: TW.C.tget(O5, rgs, regof[k])
        rows = ', '.join(G5['G'].hull([regof[k]] + list(hds[k])) for k in ROWR)
        txt = '{ path := [], md := ⟨%d, %d, %d, %d, %d, %d, %d⟩, exL := %s, shs := %s, rows := [%s], sl := %s, sh := %s }' % (
            Lf, mf, mode[2], mode[3], mode[4], 2 ** ks[0], 2 ** ks[1], G5['G'].ilist(exl), json.dumps(gr['shs']), rows, G5['num'](sl), G5['num'](sh))
        info['why'] = 'not real' if off else 'may be real'
        return dict(off=off, kp=gt(194), km=gt(196), text=txt, regof=[regof[194], regof[196]])
    return None


def lam_of(p, q):
    dp, dq = T.digits(K5, p), T.digits(K5, q)
    ks = [k for k in set(dp) | set(dq) if k != (0, 0, 0)]
    p0, q0 = float(dp.get((0, 0, 0), 0)), float(dq.get((0, 0, 0), 0))
    A = np.array([float(dp.get(k, 0)) for k in ks]); B = np.array([float(dq.get(k, 0)) for k in ks])
    cand = [0.] + [-a / b for a, b in zip(A, B) if b]
    best = (-9e9, 0.)
    for lm in cand:
        c = abs(p0 + lm * q0)
        m = (c - float(np.sum(np.abs(A + lm * B))) - p.e - abs(lm) * q.e) / max(c, 1e-300)
        best = max(best, (m, lm))
    c = abs(q0)
    m = (c - float(np.sum(np.abs(B))) - q.e) / max(c, 1e-300)
    if m > best[0]:
        s = max(float(np.sum(np.abs(A))) + abs(p0) + p.e, 1.) / max(c, 1e-300)
        best = max(best, (m * .999, 1e3 * s))
    return best


def sep_leaf(K, model, d, info):
    M5 = T.ccast(K, K5, model)
    out = []
    for k in (d['kp'], d['km']):
        m, lm = lam_of(M5[1], k[1])
        info.setdefault('sep', []).append(round(m, 3))
        if m <= 0:
            return None
        e = 0
        while abs(lm) * 2. ** e < 2 ** 24 and e < 200 and lm:
            e += 1
        c = O5.add(M5, O5.mul(O5.cstD(int(round(lm * 2. ** e)), 0, e), k))
        if not (FP.E.posT(K5, c[1]) or FP.E.negT(K5, c[1])):
            return None
        out.append((int(round(lm * 2. ** e)), e))
    return out


def sn_leaf(K, O, KY, Yc, path, e, f, keep=None):
    Y = ST.ysl(K, KY, Yc, path)
    P0 = ST.leaf_parts(K, O, Y, e, f)
    A0 = np.array([[(1. if a == b else 0.) - ctr(K, P0[0][a][b]) for b in range(6)] for a in range(6)])
    cn0 = max(sum(ST.magN(K, P0[0][a][b]) for b in range(6)) for a in range(6)) / 2. ** K.S
    Y1, P1 = None, P0
    if cn0 > .3:
        W = np.linalg.inv(A0)
        Y1 = [[(int(round(z.real * 2 ** QB)), int(round(z.imag * 2 ** QB))) for z in r] for r in W]
        Yp = [[T.csan(K, ST.sum6(O, lambda b, a=a, j=j: O.mul(O.cstD(Y1[a][b][0], Y1[a][b][1], QB), Y[b][j]))) for j in range(6)] for a in range(6)]
        P1 = ST.leaf_parts(K, O, Yp, e, f)
    q, why = 1e99, ''
    for n in range(1, NMAX + 1):
        ok, r, info = L2.leaf2(K, O, None, e, f, n, P1)
        if ok:
            return (n, r, Y1), ''
        if info.get('why') or not info.get('kraw'):
            return None, 'contraction %.2g' % info['cnorm']
        z = info['imB'][1] / max(abs(info['imB'][0]), 1e-300)
        why = 'sign %.2g' % z
        if keep is not None:
            keep.update(n=n, r=r, Y1=Y1, parts=P1)
        if n > 2 and z > .8 * q:
            break
        q = min(q, z)
    return None, why


def axis_dx(e9, sgn):
    EL, GR, KC, TW, P7, P9, DX = (HX[x] for x in ('EL', 'GR', 'KC', 'TW', 'P7', 'P9', 'DX'))
    try:
        ex = HX['regs1'](K5, O5, e9)
        e14 = list(e9) + ex
        ref = {i: HX['cen'](K5, z) for i, z in enumerate(e14)}
        v = dict(ref)
        EL.run_pt(HX['steps'](sgn)[:21], v)
        vb = lambda q: v[P7.C0.index(q)] if q in P7.C0 else v[14 + P7.BASE.index(q)]
        md = P9.choose({n: vb(n) for n in ('r2', 'r3', 'a22', 'x2', 'x3', 'y2', 'y3', 'e3', 'f3', 'd12', 'd13', 'd23')})
        st = HX['stepsX'](sgn, tuple(md) + (1, 0), (0, 0), (0, 0, 1))
        rf = dict(ref)
        EL.run_pt(st, rf)
        gr = GR.grade_lean(st, 14, rf, ix={i: 0 for i in range(14)})
        kins, regof = KC.compile_prog(gr['gsteps'], 14)
        rgs, _f, _ff = TW.run_kins(K5, O5, list(e14), [tuple(x) for x in kins])
        w = [0., 0., 0.]
        for nm, wt in (('H', 1.), ('Gp_0p', 1.)):
            z = TW.C.tget(O5, rgs, regof[DX.IX[nm]])
            dr, di = T.digits(K5, z[0]), T.digits(K5, z[1])
            c = [abs(complex(float(dr.get(t, 0)), float(di.get(t, 0)))) for t in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
            q = sum(c) + 1e-300
            for k in range(3):
                w[k] += wt * c[k] / q
        return w
    except Exception:
        return None


BOX = [[0.] * 3, [0.] * 3]
ALONE = os.environ.get('SN_ALONE') == '1'


DEEP = int(os.environ.get('DS_DEEP', '0')); SNS = int(os.environ.get('DS_SNS', '0')); SPATH = [0]


def tree(ct, ch, top, sgn, maxl, maxd, end):
    K, O = ct.KM, C.rops(ct.KM)
    ST.ROWS, ST.KILL = FP.FW.PROGS['factored_mix1']
    KY = ct.Ks[4]
    env = ct.envK
    envF = RA.envRestrAff(K, 2, 1, 0, 0, env) if top else None
    st = dict(t1=0, ms=0, mx=0, dz=0, sn=0, re=0, se=0, dw=0, dv=0, dx=0, sz=0, ea=0, tea=0., eb=0, teb=0., ec=0, tec=0., ed=0, ted=0., split=0, evals=0, deep=0)

    pc0, h0 = [int(v) / 2. ** 64 for v in ct.r['box']['pc']] if hasattr(ct, 'r') else BOX[0], [int(v) / 2. ** 64 for v in ct.r['box']['h']] if hasattr(ct, 'r') else BOX[1]

    def sub(path):
        pc, h = list(pc0), list(h0)
        for a, k in path:
            h[a] /= 2; pc[a] += h[a] if k else -h[a]
        return pc, h

    def go(e, f, path, wd):
        sh = she = None
        if time.time() > end:
            raise Stop('time')
        st['evals'] += 1
        why, keep = [], {}
        for kind in ORDER:
            if kind in ('mx', 'dn', 'dx') and len(path) < DEEP:
                continue
            if kind == 'dn':
                info = {}
                x = HX['try_dx'](K5, O5, [T.ccast(K, K5, z) for z in e[:9]], [], sgn, info)
                if x:
                    o_, oc_ = FL9.ZZ.P4, FL9.ZZ._pc
                    try:
                        FL9.ZZ.P4, FL9.ZZ._pc = FL9.PROGS['lstd']; b = NBox.of(K, e, sub(path), sgn)
                    finally:
                        FL9.ZZ.P4, FL9.ZZ._pc = o_, oc_
                    if b.kind == 'z':
                        st['dx'] += 1; st['deep'] = max(st['deep'], len(path))
                        return ('dn', x if x.startswith('.') else '.dx ' + x, b.tx)
                    info['why'] = 'mn ' + str(b.why)[:50]
                why.append('dn ' + str(info.get('why'))[:60])
            if kind in ('dw', 'dv', 'dx'):
                info = {}
                x = (HX if kind == 'dx' else HZ)['try_' + kind](K5, O5, [T.ccast(K, K5, z) for z in e[:9]], [], sgn, info)
                if x:
                    st[kind] += 1; st['deep'] = max(st['deep'], len(path))
                    return ('z1', x if x.startswith('.') else '.%s %s' % (kind, x))
                why.append('%s %s' % (kind, str(info.get('why'))[:60]))
            if kind == 'ms':
                x = HZ['G'].try_m(K5, O5, [T.ccast(K, K5, z) for z in e[:9]], [], sgn)
                if x:
                    st['ms'] += 1; st['deep'] = max(st['deep'], len(path))
                    return ('x', 'Sum.inr (.dz (.a (%s)))' % x)
            if kind == 'sz':
                x, rm, w = SZL.leaf(K, K5, O5, e, [], sgn)
                if x:
                    st['sz'] += 1; st['deep'] = max(st['deep'], len(path))
                    return ('s3', x)
                why.append('sz ' + str(w)[:40])
            if kind == 'ea':
                tq = time.time(); x, w, we = EA.leaf(K, K5, O5, e, [], sgn); st['tea'] = round(st['tea'] + time.time() - tq, 2)
                if x:
                    k_ = 'ea' if x[0] == 'E' else 'sz'
                    st[k_] += 1; st['deep'] = max(st['deep'], len(path))
                    return ('ea' if x[0] == 'E' else 's3', x[1])
                why.append('ea ' + str(w)[:60])
                if we is not None and sum(float(q) for q in we) > 0:
                    q_ = sum(float(q) for q in we); she = [float(q) / q_ for q in we]
            if kind == 'eb':
                tq = time.time(); x, w, we = EB.leaf(K, K5, O5, e, [], sgn); st['teb'] = round(st['teb'] + time.time() - tq, 2)
                if x:
                    st['eb'] += 1; st['deep'] = max(st['deep'], len(path)); assert x[0] == 'B', x[0]
                    return ('eb', x[1])
                why.append('eb ' + str(w)[:60])
            if kind == 'ed':
                tq = time.time(); x, w, we = ED.leaf(K, K5, O5, e, [], sgn); st['ted'] = round(st['ted'] + time.time() - tq, 2)
                if x:
                    st['ed'] += 1; st['deep'] = max(st['deep'], len(path)); assert x[0] in ('C', 'S'), x[0]
                    return ('ed' if x[0] == 'C' else 's3', x[1])
                why.append('ed ' + str(w)[:60])
                if we is not None and sum(float(q) for q in we) > 0:
                    q_ = sum(float(q) for q in we); she = [float(q) / q_ for q in we]
            if kind == 'ec':
                tq = time.time(); x, w, we = EC.leaf(K, K5, O5, e, [], sgn); st['tec'] = round(st['tec'] + time.time() - tq, 2)
                if x:
                    st['ec'] += 1; st['deep'] = max(st['deep'], len(path)); assert x[0] == 'B', x[0]
                    return ('ec', x[1])
                why.append('ec ' + str(w)[:60])
                if we is not None and sum(float(q) for q in we) > 0 and any(y.startswith('ea') and 'division' in y for y in why):
                    q_ = sum(float(q) for q in we); she = [float(q) / q_ for q in we]
            if kind == 'mx':
                x, w, sh_ = one9(K, e, sub(path), sgn)
                if x:
                    st[w] = st.get(w, 0) + 1; st['deep'] = max(st['deep'], len(path))
                    return ('x', x)
                why.append('mx ' + w); sh = sh_
            if kind == 't1' and ST.st1B(K, e):
                st['t1'] += 1; st['deep'] = max(st['deep'], len(path))
                return ('t1',)
            if kind == 're':
                info = {}
                x = HZ['try_re'](K5, O5, [T.ccast(K, K5, z) for z in e[:9]], [], sgn, info)
                if x:
                    st['re'] += 1; st['deep'] = max(st['deep'], len(path))
                    return ('z1', x)
                why.append('re ' + str(info.get('why')))
            if kind == 'sn' and top and all(h for q, h in path if q == 2) and SPATH[0] + sum(1 for q, h in path if q == 2) >= SNS:
                x, w = sn_leaf(K, O, KY, ct.Y, path, e, f, keep)
                if x:
                    if ALONE:
                        st['sn'] += 1; st['deep'] = max(st['deep'], len(path))
                        return ('sn',) + x
                    b = NBox.of(K, e, sub(path), sgn)
                    if b.kind == 'z':
                        st['sn'] += 1; st['deep'] = max(st['deep'], len(path))
                        return ('sn',) + x + (b.tx,)
                    w = 'mn ' + str(b.why)[:60]
                why.append('sn ' + w)
        if 'se' in ORDER:
            info = {}
            d = re_data([T.ccast(K, K5, z) for z in e[:9]], sgn, info)
            if d is not None and (keep or not top):
                mod = b_model(K, O, keep['parts'], keep['n'], keep['r'], e) if top else FP.E.kmulT(K, e, ST.KILL[0], ST.gd(ST.KILL[1], 0, 0), ST.gd(ST.KILL[1], 1, 0))
                x = sep_leaf(K, mod, d, info)
                if x:
                    st['se'] += 1; st['deep'] = max(st['deep'], len(path))
                    return ('se', x, (keep['n'], keep['r'], keep['Y1']) if top else None, d['text'])
            why.append('se %s %s' % (info.get('why'), info.get('sep')))
        if len(path) >= maxd or st['t1'] + st['ms'] + st['mx'] + st['dz'] + st['sn'] + st['re'] + st['se'] + st['dw'] + st['dv'] + st['dx'] + st['sz'] + st['ea'] + st['eb'] + st['ec'] + st['ed'] >= maxl:
            raise Stop('; '.join(why) + ' [%s]' % ','.join('%d%s' % (a, '-+'[int(b)]) for a, b in path))
        a = max((0, 1, 2), key=lambda k: wd[k])
        if she is not None and not (top and all(h for q, h in path if q == 2)):
            sh = she
        if sh is not None and not (top and all(h for q, h in path if q == 2)):
            cn = [sum(1 for q in path if q[0] == k) for k in range(3)]; a = max((0, 1, 2), key=lambda k: float(sh[k]) - .08 * cn[k])
        if top and any('contraction' in x for x in why) and sum(1 for q in path if q[0] == 2) < 4:
            a = 2
        if 'dx' in ORDER and any(x.startswith('dx cover') for x in why):
            q = axis_dx([T.ccast(K, K5, z) for z in e[:9]], sgn)
            if q:
                a = max((0, 1, 2), key=lambda k: q[k])
        w2 = list(wd); w2[a] /= 2
        st['split'] += 1
        hi = go(ST.cres_env(K, a, True, e), f if a == 2 or not top else ST.cres_env(K, a, True, f), path + [(a, True)], w2)
        lo = go(ST.cres_env(K, a, False, e), f if a == 2 or not top else ST.cres_env(K, a, False, f), path + [(a, False)], w2)
        return ('split', a, lo, hi)

    try:
        return go(env, envF, [], list(ch)), 'ok', st
    except Stop as ex:
        return None, str(ex), st


PORT = [(x.split(':')[0].split(','), int(x.split(':')[1]), float(x.split(':')[2]), int((x.split(':') + ['0'])[3])) for x in os.environ.get('DS_PORT', '').split(';') if x]


def port(ct, ch, top, sgn, maxl, maxd, secs, two=False):
    global ORDER, DEEP
    if not PORT or two: return tree(ct, ch, top, sgn, maxl, maxd, time.time() + secs)
    o0, d0 = ORDER, DEEP; w = []; out = None
    for i, (o, d, tl, td) in enumerate(PORT):
        ORDER, DEEP = o, d; t, why, st = tree(ct, ch, top, sgn, maxl, td or maxd, time.time() + tl); st['setting'] = i; out = (t, why, st)
        if t is not None: break
        w.append('%d %s' % (i, str(why)[:150]))
    ORDER, DEEP = o0, d0; return out if out[0] is not None else (None, ' || '.join(w), out[2])


FN = None


def has_sn(t): return has_sn(t[2]) or has_sn(t[3]) if t[0] == 'split' else t[0] == 'sn'


def face_tree(r, lf):
    global FN
    if FN is None:
        q = open(G0 + 'p31/creg/py/face_n_v6.py').read(); q = q[:q.rindex("if __name__ == '__main__':")]; a = q.index("s = open('"); b = q.index("FP, RA, ST, T, NBox, FL9 ="); av = list(sys.argv); FN = {'__name__': 'fn4', 'g': globals()}
        exec(compile(q[:a] + q[b:], 'face_n_v6', 'exec'), FN); sys.argv = av
    t, bad = FN['tree'](r, lf, int(os.environ.get('FN_MD', '10')), float(os.environ.get('FN_TL', '60'))); return (t, '') if not bad else (None, 'face tree open %d: %s' % (len(bad), str(bad[0])[:160]))


def work(task):
    row, path, maxp, maxl = task
    t0 = time.time()
    cid, lf = LST[row][:2]
    if cid not in PAR:
        if len(PAR) > 8:
            PAR.clear()
        PAR[cid] = ParentW(R[cid])
    P = PAR[cid]
    b = PP.sub_box(P.pc, P.h, path)
    if b is None:
        return row, path, 'open', (None, 'odd'), time.time() - t0
    top = int(b[0][2]) + int(b[1][2]) == ONE; SPATH[0] = sum(1 for q, h in path if q == 2)
    setw_all(P.W)
    r, w, ch = FS.try_fac(P, path, CD)
    if r is not None:
        r['kit'] = dict(S=64, W=P.W)
    why, rr, tr = 'record ' + str(w), 1., time.time() - t0
    if r is not None:
        rr = max(max(int(a), int(c)) / abs(complex(int(x[0]), int(x[1]))) for a, c, x in zip(r['radii']['rR'], r['radii']['rI'], r['seed']['x0']))
        r['id'], r['chart'] = cid + '#F' + ','.join('%d%s' % (a, '-+'[int(bool(hi))]) for a, hi in path), 'factored_mix1'
        r['orders'] = dict(cdeg=CD, ydeg=4, gR=12, gM=7)
        ct = FP.Cert(r)
        face, fok = None, False
        if top:
            fok, rRp, rIp, asym = FP.face_sym(ct, ct.X, ct.Y, ct.Ks[4], FP.FW.PROGS['factored_mix1'][0])
            face = dict(ok=fok, rRp=rRp, rIp=rIp, asym_ratio=float('%.4g' % asym))
        BOX[:] = [[int(v) / 2. ** 64 for v in r['box']['pc']], [int(v) / 2. ** 64 for v in r['box']['h']]]
        if top and not fok:
            t, why, st = port(ct, ch, False, 1 if lf == 'A' else -1, maxl, int(os.environ.get('DS_TD', '9')) if rr < 1e-6 else int(os.environ.get('DS_TDR', '4')), float(os.environ.get('DS_TL', '600')))
            if t is not None:
                r.update(census_id=cid, lift=lf, top=False, face=None, ftree=t, stats=st, rrel=float('%.2g' % rr), cpu=round(time.time() - t0, 1), at_one=True)
                return row, path, 'done', json.dumps(r), time.time() - t0
            order = sorted(range(3), key=lambda a: -ch[a]); ax = next((a for a in order if PP.sub_box(P.pc, P.h, path + ((a, 0),)) is not None), None)
            return row, path, 'open' if ax is None or len(path) >= maxp else 'split', (ax, 'face check fails rrel %.0e asym %.1e; %s' % (rr, asym, str(why)[:150])), time.time() - t0
        two = top and fok and SPATH[0] >= int(os.environ.get('DS_S2', '3')) and 'DS_TL2' in os.environ
        t, why, st = port(ct, ch, top and fok, 1 if lf == 'A' else -1, maxl, int(os.environ['DS_TD2']) if two else int(os.environ.get('DS_TD', '9')) if rr < 1e-6 else int(os.environ.get('DS_TDR', '4')), float(os.environ['DS_TL2'] if two else os.environ.get('DS_TL', '600')), two)
        if t is not None:
            r.update(census_id=cid, lift=lf, top=top, face=face, ftree=t, stats=st, rrel=float('%.2g' % rr), cpu=round(time.time() - t0, 1))
            if not (top and has_sn(t)): return row, path, 'done', json.dumps(r), time.time() - t0
            nt, wn = face_tree(r, lf); r['cpu'] = round(time.time() - t0, 1)
            if nt is not None: r['ntree'] = nt; return row, path, 'done', json.dumps(r), time.time() - t0
            why = wn
        why = '%s face %s %s' % (why, fok if top else '-', {x: st[x] for x in ('t1', 'ms', 'mx', 'dz', 'sn', 'sz', 'ea', 'tea', 'eb', 'teb', 'ec', 'tec', 'ed', 'ted', 'evals')})
    order = sorted(range(3), key=lambda a: -ch[a]) if ch else [2, 0, 1]
    ax = next((a for a in order if PP.sub_box(P.pc, P.h, path + ((a, 0),)) is not None), None)
    return row, path, 'open' if ax is None or len(path) >= maxp else 'split', (ax, '%s rrel %.0e ch %s rec %.1f s' % (why, rr, ['%.0e' % c for c in ch] if ch else None, tr)), time.time() - t0


if __name__ == '__main__':
    recf, lstf, outd, nw, secs, maxp, maxl = _a[1:8]
    R = {json.loads(ln)['id']: json.loads(ln) for ln in open(recf)}
    LST = [ln.rstrip('\n').split('\t') for ln in open(lstf)]
    LST = [(q[1], q[2], tuple((int(z[0]), 1 if z[1] == '+' else 0) for z in q[8].split(',')) if len(q) > 8 and q[8] else ()) for q in LST if q[1] in R]
    PAR = {}
    want = list(range(len(LST))) if len(_a) < 9 or _a[8] == "ALL" else [int(x) for x in (open(_a[8][1:]).read() if _a[8][0] == "@" else _a[8]).split(",")]
    todo, m, left = [], 0, {}
    for k in want:
        heapq.heappush(todo, (1., k, m, LST[k][2])); m += 1; left[k] = 1
    os.makedirs(outd, exist_ok=True)
    fo, fx = open(outd + '/parts.jsonl', 'a'), open(outd + '/open.jsonl', 'a')
    t0, end = time.time(), time.time() + float(secs)
    ctx = MPR.get_context('fork')
    qi, qo = ctx.Queue(), ctx.Queue()

    def loop():
        for t in iter(qi.get, None):
            try:
                qo.put(work(t))
            except Exception as ex:
                qo.put((t[0], t[1], 'open', (None, 'error %s %s' % (type(ex).__name__, str(ex)[:200])), 0.))

    ws = [ctx.Process(target=loop, daemon=True) for _ in range(int(nw))]
    for w in ws:
        w.start()
    busy, cpu, tot = 0, 0., dict(done=0, split=0, open=0)
    parts, leaves, bad = {}, {}, {}
    CMX, ncont = int(os.environ.get('DS_CM', '3')), {}
    print('START lifts %d workers %s' % (len(want), nw), flush=True)
    last = time.time()
    SHOW = os.environ.get('DS_SHOW') == '1'; hand = set()
    while (todo or busy) and time.time() < end:
        while todo and busy < int(nw) + 2:
            _v, k, _m, p = heapq.heappop(todo)
            qi.put((k, p, int(maxp), int(maxl))); busy += 1; hand.add((k, p))
        try:
            k, p, kind, pay, s = qo.get(timeout=1.0)
        except Exception:
            continue
        busy -= 1; cpu += s; tot[kind] += 1; hand.discard((k, p))
        pt = ','.join('%d%s' % (a, '-+'[b]) for a, b in p)
        if kind == 'done':
            r = json.loads(pay)
            fo.write(json.dumps(dict(row=k, id=LST[k][0], lift=LST[k][1], path=[[a, b] for a, b in p], rec=r)) + '\n'); fo.flush()
            q = parts.setdefault(k, dict(n=0, t1=0, ms=0, mx=0, dz=0, sn=0, re=0, dx=0, sz=0, ea=0, eb=0, ec=0, ed=0))
            q['n'] += 1
            for x in ('t1', 'ms', 'mx', 'dz', 'sn', 're', 'dx', 'sz', 'ea', 'eb', 'ec', 'ed'):
                q[x] += r['stats'][x]
            left[k] -= 1
            if SHOW:
                print('%5.0f DONE %d %s %s %.0f s' % (time.time() - t0, k, pt, r['stats'], s), flush=True)
        elif kind == 'split' and 'record contain' in str(pay[1]) and ncont.get((k, p), 0) >= CMX:
            fx.write(json.dumps(dict(row=k, id=LST[k][0], lift=LST[k][1], path=[[a, b] for a, b in p], why='contain %d times: %s' % (CMX + 1, pay))) + '\n'); fx.flush()
            bad[k] = bad.get(k, 0) + 1; left[k] -= 1
        elif kind == 'split':
            if 'record contain' in str(pay[1]):
                for b in (0, 1):
                    ncont[(k, p + ((pay[0], b),))] = ncont.get((k, p), 0) + 1
            left[k] += 1
            if SHOW or len(p) >= 14:
                print('%5.0f SPLIT %d %s %s %.0f s' % (time.time() - t0, k, pt, pay, s), flush=True)
            for b in (0, 1):
                heapq.heappush(todo, (2. ** -(len(p) + 1), k, m, p + ((pay[0], b),))); m += 1
        else:
            fx.write(json.dumps(dict(row=k, id=LST[k][0], lift=LST[k][1], path=[[a, b] for a, b in p], why=str(pay))) + '\n'); fx.flush()
            bad[k] = bad.get(k, 0) + 1; left[k] -= 1
        if left[k] == 0:
            print('%5.0f %s %d %s %s %s open %d' % (time.time() - t0, 'WHOLE' if not bad.get(k) else 'OPEN', k, LST[k][0], LST[k][1], parts.get(k), bad.get(k, 0)), flush=True)
        if time.time() - last > 30:
            last = time.time()
            print('%5.0f state done %d split %d open %d queue %d cpu %.0f' % (time.time() - t0, tot['done'], tot['split'], tot['open'], len(todo), cpu), flush=True)
    for v, k, _m, p in todo:
        fx.write(json.dumps(dict(row=k, id=LST[k][0], lift=LST[k][1], path=[[a, b] for a, b in p], why='not reached')) + '\n')
    for k, p in sorted(hand):
        fx.write(json.dumps(dict(row=k, id=LST[k][0], lift=LST[k][1], path=[[a, b] for a, b in p], why='in work at the end')) + '\n')
    fx.flush()
    print('END %s queue %d running %d cpu %.0f whole %d of %d' % (tot, len(todo), busy, cpu, sum(1 for k in want if left[k] == 0 and not bad.get(k)), len(want)), flush=True)
    for w in ws:
        w.terminate()
