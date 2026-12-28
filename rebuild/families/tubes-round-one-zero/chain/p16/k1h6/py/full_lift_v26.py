import json
import os
import sys
import time
from fractions import Fraction as F
import numpy as np_

_a = list(sys.argv)
os.environ.setdefault('K1_DO', '10')
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k1_tree_v9t as R
import fastdigits_v1
fastdigits_v1.install(R.TR.G.T)
sys.argv = [_a[0], 'x', 'x', '0', '0', 'NONE']
sys.path.insert(0, '@ROOT@/p06/py')
import ds_thin_search_v3 as S
sys.argv = _a
OWN, HALF, HD = os.environ.get('OWN', '0') == '1', os.environ.get('HALF', '0') == '1', int(os.environ.get('HD', '9'))
OD = int(os.environ.get('OD', '7')); PC = S.PC; _law0, _try0 = PC.LW.lawLbl, S.tryk; MK = dict(own=False, full=[], dep=0, n=dict(own=0, half=0))


def _law(rX, rY, rU, sl, sh):
    L = _law0(rX, rY, rU, sl, sh); MK['full'] = list(L); MK['own'] = False
    if OWN and (MK['dep'] >= OD or MK['n']['own']) and 18 in L and all(c & 4 or c & 18 == 18 for c in L) and not set(L) <= ({18, 31} if sh >= 1 else {18}): MK['own'] = True; return [18]
    return L


def _tryk(kind, KM, O, env, path, sgn, info):
    MK['own'] = False; tx = _try0(kind, KM, O, env, path, sgn, info)
    if tx: return ('OWN%s:' % '.'.join(map(str, MK['full'])) + tx) if kind != 'm' and MK['own'] else tx
    return None


PC.LW.lawLbl = _law; S.tryk = _tryk


def _half_twin():
    import inspect
    t = inspect.getsource(PC.try_pc)
    for x, y in (("def try_pc(KM, O, env, path, sgn, info, want_text=True):", "def try_pc_half(KM, O, env, path, sgn, info, want_text=True):"),
                 ("if c is None: bad.append(j); cov.append((Fr(0), []))", "if c is None:\n                bad.append(j); cov.append((Fr(0), []))\n                if j > 1: info['why'] = 'labels beyond 1'; return None"),
                 ("    if bad: info['why'] = 'labels'; return None\n", "    if not bad: info['why'] = 'usual leaf'; return None\n    if not set(bad) <= {0, 1}: info['why'] = 'labels beyond 1'; return None\n")):
        assert t.count(x) == 1, ('pc_twin_v1 has changed', x[:50]); t = t.replace(x, y)
    d = {}; exec(compile(t, 'try_pc_half', 'exec'), PC.__dict__, d); return d['try_pc_half']


try_pc_half = _half_twin()


def pc_half(KM, O, env, path, sgn):
    MK['own'] = False
    with S.H.high(S.G, S.TT, S.TT): tx = try_pc_half(KM, O, env, [list(x) for x in path], sgn, {'all': 1}, want_text=True)
    return (('OWN%s:' % '.'.join(map(str, MK['full'])) if MK['own'] else '') + 'HALF%s:' % '.'.join(map(str, MK['full'])) + tx) if tx else None


def marks(leaves):
    o, h, t, w = [], [], [], []
    for x in leaves:
        v = None; q = {}
        for m in ('OWN', 'HALF'):
            q[m] = x.startswith(m)
            if q[m]: c, _, x = x.partition(':'); v = [int(y) for y in c[len(m):].split('.')]
        o.append(q['OWN']); h.append(q['HALF']); t.append(x); w.append(v)
    return ('half' if any(h) else 'pairO' if any(o) else 'pair'), t, o, h, w


def pairpart(path, rec, tree, leaves):
    k, t, o, h, w = marks(leaves); q = dict(path=path, kind=k, rec=rec, tree=tree, leaves=t)
    if any(o): q['own'] = [int(x) for x in o]
    if any(h): q['half'] = [int(x) for x in h]
    if any(o) or any(h): q['law'] = w
    MK['n']['own'] += any(o); MK['n']['half'] += any(h); return q


DZ, DZAX, PD = os.environ.get('DZ', '1') == '1', os.environ.get('DZAX', '1') == '1', int(os.environ.get('PD', '99'))
if DZ: import dzleaf_v2 as DL
FARMAX = float(os.environ.get('FARMAX', '0'))
if DZ:
    import dz_prog_far_v4 as FP3
    assert 'p02' in FP3.__file__
    ZZ = DL.D.Z; import dz_prog_c123_v1 as FC1
    import dz_prog_far2_v1 as FA2
    FA2.C0, FA2.BASE, FA2.UB, FA2.IV = ZZ.P4.C0, ZZ.P4.BASE, ZZ.P4.UB, ZZ.P4.IV; FC1.C0, FC1.BASE, FC1.UB, FC1.IV = ZZ.P4.C0, ZZ.P4.BASE, ZZ.P4.UB, ZZ.P4.IV; PROGS = {'std': (ZZ.P4, {}), 'far': (FP3, {}), 'c123': (FC1, {}), 'far2': (FA2, {}), 'far23': (FP3, {})}; FP3.C0, FP3.BASE, FP3.UB, FP3.IV = ZZ.P4.C0, ZZ.P4.BASE, ZZ.P4.UB, ZZ.P4.IV
PRG = {}
FAR2MAX = float(os.environ.get('FAR2MAX', '0'))
CLU = float(os.environ.get('CLU', '0'))
V6C = int(os.environ.get('V6C', '12'))


EXCH = [False]
if DZ:
    import dz_x23_v1 as X23
    _tm = DL.D.G.try_m
    def _try_m(K, O, e9, rel, sgn, *a):
        mt = _tm(K, O, e9, rel, sgn, *a)
        if EXCH[0] and not mt and sys._getframe(1).f_code.co_name == 'go' and sys._getframe(1).f_code.co_filename.endswith('dz_tree_v26.py'): x = X23.x23(K, O, e9); e9[:] = x if x is not None else [O.zero] * 9
        return mt
    DL.D.G.try_m = _try_m


def set_prog(which):
    EXCH[0] = which == 'far23'
    ZZ.P4, ZZ._pc = PROGS[which]; PRG.clear()
    if which != 'std': PRG['prog'] = which
INN, DI, IT, IN_N, FTI = os.environ.get('IN', '1') == '1', int(os.environ.get('DI', '11')), int(os.environ.get('IT', '7')), int(os.environ.get('IN_N', '60')), os.environ.get('FT', '1') == '1'
if FTI: import fresh_tight_v1 as FTI_
TREE = os.environ.get('TREE', '0') == '1'
EL_ = os.environ.get('EL', '1') == '1'
EL23, ELF = os.environ.get('EL23', '0'), os.environ.get('ELF', 'lstd')
if DZ and EL_:
    import eleaf_v9 as EL, dz_prog_lstd_v1 as LS_, dz_prog_lfar_v1 as LFA_, pre_old_v1 as PO_, fastbox_v1 as FB_
    FB_.install(EL.D, EL, PO_); PO_.install(EL.D, EL, FB_)
    LFA_.C0, LFA_.BASE, LFA_.UB, LFA_.IV = PROGS['std'][0].C0, PROGS['std'][0].BASE, PROGS['std'][0].UB, PROGS['std'][0].IV; PROGS['lfar'] = (LFA_, {})
    LS_.C0, LS_.BASE, LS_.UB, LS_.IV = PROGS['std'][0].C0, PROGS['std'][0].BASE, PROGS['std'][0].UB, PROGS['std'][0].IV; PROGS['lstd'] = (LS_, {})
START = {tuple(l.split('\t')[:2]): tuple(map(int, l.split('\t')[2].split(','))) for l in open(os.environ['OLD_START'])} if os.environ.get('OLD_START') else {}
PLD, IT2, IN2 = int(os.environ.get('PLD', '8')), int(os.environ.get('IT2', '20')), int(os.environ.get('IN2', '400'))
DO0, REG, PAIR = R.DO0, float(os.environ.get('REGSECS', '240')), float(os.environ.get('PAIRSECS', '150'))
nm = lambda p: ''.join('%d%s' % (int(a), '+' if h else '-') for a, h in p)


class LiftB(R.LiftS):
    pairs, npc, npcok, dep_, ndz, ndzok, nin, ninok, nft, nin2, nin2ok = [], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0

    def fresh(self, path):
        f = super().fresh(path)
        if f is not None or not FTI: return f
        try: r, why, _ = FTI_.tight(self.par, path)
        except Exception: return None
        if r is None: return None
        self.nft += 1; r = dict(r, orders=self.rec['orders'], kit=self.rec['kit'], chart=self.rec['chart']); self.st['certs'] += 1
        return r, R.TR.K.rec_env(r, self.W)

    def want(self, path, bz):
        if bz.share is None: return len(path) >= DI
        c = [sum(1 for b, _ in path if b == a) for a in range(3)]
        return len(path) >= DI or sum(float(bz.share[a]) for a in range(3) if c[a] >= self.v2[a]) > 0.3

    def inner(self, r, path, b):
        self.nin += 1; t = self.mtr(r, IT, IN_N, b)
        if t is None: return False
        self.ninok += 1; return self.put(r, path, t[0], t[1])

    def atlim(self, path):
        return all(sum(1 for b, _ in path if b == a) >= self.v2[a] for a in (0, 1))

    def last_try(self, r, path, b):
        lim = self.atlim(path)
        if not lim and len(path) < PLD: return False
        KM, O, env = S.G.root_env(S.PC.rec_of(r), S.G.kits(64, self.W)); self.npc += 1; self.dep_ = MK['dep'] = len(path)
        for kd in ('ps', 'pc'):
            i = {}; tx = S.tryk(kd, KM, O, env, (), self.sgn, i)
            if tx: break
            if i.get('why') == 'flag': break
        if tx:
            self.npcok += 1; self.pairs.append(pairpart([[a, bool(h)] for a, h in path], {k: r[k] for k in ('box', 'seed', 'radii')}, '.leaf', [tx])); return True
        if lim and IT2 and INN and b.share is not None and sum(1 for a, _ in path if a == 2) % 2 == 0:
            self.nin2 += 1; t = self.mtr(r, IT2, IN2, b)
            if t is not None: self.nin2ok += 1; return self.put(r, path, t[0], t[1])
        return False

    nel, nelok, tel = 0, 0, 0.

    def one(self, r, pin=()):
        pr = PRG.get('prog'); R2 = DL.full(r, self.W); b = DL.D.Box(R2, [[int(a), int(k)] for a, k in pin], self.sgn, None, 0)
        if b.kind: b.tm = 'Sum.inr (.%s (%s))' % ('df' if pr == 'far' and b.kind == 'z' else 'dz', b.tx); return b
        if not EL_ or (pr == 'far23' and EL23 == '0'): return b
        o, oc = ZZ.P4, ZZ._pc; t0 = time.time(); self.nel += 1
        try: ZZ.P4, ZZ._pc = PROGS[EL23 if pr == 'far23' else ELF if pr == 'far' else 'lstd']; e = FB_.base(EL, b) if pr != 'far23' and b.e14 is not None else EL.leaf(r, self.sgn, self.W, pin)
        finally: ZZ.P4, ZZ._pc = o, oc
        self.tel += time.time() - t0
        if e.kind: self.nelok += 1; e.tm = 'Sum.inl %s' % e.tx if e.kind == 'z' else 'Sum.inr (.dz (%s))' % e.tx; e.new = True; return e
        if e.share is not None: b.share = e.share if b.share is None or e.at1 else (np_.asarray(b.share, float) + np_.asarray(e.share, float)) / 2
        b.ew = e.why; b.esc = e.sc; return b

    def mtr(self, r, depth, nodes, first=None):
        n = [0]
        def go(p, d, b=None):
            if b is None:
                if n[0] >= nodes: return None
                n[0] += 1; b = self.one(r, p)
            if b.kind: return '.leaf', [b]
            if d == 0: return None
            c = [sum(1 for q in p if q[0] == a) for a in range(3)]; ax = max(range(3), key=lambda a: float(b.share[a]) - 0.06 * c[a]) if b.share is not None else min(range(3), key=lambda a: (c[a], a))
            if n[0] + 2 > nodes: return None
            ks = [self.one(r, p + [[ax, h]]) for h in (0, 1)]; n[0] += 2; out = [None, None]
            for h in sorted((0, 1), key=lambda h: (ks[h].kind is not None, getattr(ks[h], 'esc', None) or 0.)):
                out[h] = go(p + [[ax, h]], d - 1, ks[h])
                if out[h] is None: return None
            return '(.node %d %s %s)' % (ax, out[0][0], out[1][0]), out[0][1] + out[1][1]
        return go([], depth, first)

    def put(self, r, path, t, L):
        rc = {k: r[k] for k in ('box', 'seed', 'radii')}; P = [[a, bool(h)] for a, h in path]; lab = sorted({int(v) for x in L for v in getattr(x, 'lab', [])}); nr = sum(getattr(x, 'nrun', 0) for x in L)
        if any(getattr(x, 'new', False) for x in L): self.pairs.append(dict(path=P, kind='mx', rec=rc, tree=t, leaves=[x.tm for x in L], labels=lab, runs=nr))
        else: self.pairs.append(dict(path=P, kind='dz', **PRG, rec=rc, tree=t, leaves=[x.tx for x in L], labels=lab, runs=nr))
        return True

    def shk(self, bz):
        return bz.share is not None or PRG.get('prog') == 'far23'

    def dz(self, r, path):
        DL.D.setw(int(self.W)); b = self.one(r); self.ndz += 1
        if not b.kind: return b
        self.ndzok += 1; return self.put(r, path, '.leaf', [b])

    def pc1(self, r):
        KM, O, env = S.G.root_env(S.PC.rec_of(r), S.G.kits(64, self.W))
        i = {}; self.npc += 1; tx = S.tryk('pc', KM, O, env, (), self.sgn, i)
        if not tx and HALF and self.dep_ >= HD and i.get('why') == 'labels': tx = pc_half(KM, O, env, [], self.sgn)
        if tx: self.npcok += 1
        return ('.leaf', [tx]) if tx else None

    def top(self, path, kit):
        if time.time() - self.t0 > self.lim: return self.late(path)
        try: return self.top1(path, kit)
        except R.Stop as ex:
            if 'time' not in str(ex): raise
            return self.late(path)

    def top1(self, path, kit):
        Q = R.Q; self.tick(path)
        t = self.easy(kit, path)
        if t: return t
        KM, O, env = kit; node = dict(depth=len(path)); pl = self.places(path); f = self.fresh(path) if path else None; bz = None
        if DZ and not pl and f is not None and len(path) >= DI:
            r, k2 = f; n0 = dict(self.st); t = self.mtree(path, k2, Q.M.MT)
            if t: self.store(path, r, t); return None
            self.st.update({k: v for k, v in n0.items() if k not in ('nodes', 'maxdep')})
            bz = self.dz(r, path)
            if bz is True: return None
            if INN and self.shk(bz) and self.want(path, bz) and self.inner(r, path, bz): return None
            if self.last_try(r, path, bz): return None
        if DZ and pl and f is not None:
            bz = self.dz(f[0], path)
            if bz is True: return None
            if INN and self.shk(bz):
                if self.want(path, bz) and self.inner(f[0], path, bz): return None
            if self.last_try(f[0], path, bz): return None
        if f is not None and not pl and bz is None:
            r, k2 = f; n0 = dict(self.st); t = self.mtree(path, k2, Q.M.MT)
            if t: self.store(path, r, t); return None
            self.st.update({k: v for k, v in n0.items() if k not in ('nodes', 'maxdep')})
        if (pl or len(path) >= min(9, self.do)) and len(path) >= V6C:
            if not path or f is None:
                t = self.close(kit, node)
                if t: return t
            if f is not None:
                r, k2 = f; n0 = dict(self.st); n2 = dict(depth=len(path)); t = self.easy(k2, path) or self.close(k2, n2)
                if not t:
                    self.tick(path)
                    if DZ and bz is None:
                        bz = self.dz(r, path)
                        if bz is True: return None
                        if INN and bz.share is not None and self.want(path, bz) and self.inner(r, path, bz): return None
                    self.dep_ = MK['dep'] = len(path); p = self.pc1(r) if not DZ or len(path) >= PD else None
                    if p:
                        self.pairs.append(pairpart([[a, bool(b)] for a, b in path], {k: r[k] for k in ('box', 'seed', 'radii')}, p[0], p[1])); return None
                if not t and self.err(n2) < 0.02:
                    try:
                        ax = self.axis(n2, path)
                        t = '(.node %d %s %s)' % ((ax,) + tuple(self.tree(path + [(ax, h)], (k2[0], k2[1], R.T.kid(k2[0], k2[2], ax, h)), 1) for h in (False, True)))
                    except R.Stop as ex:
                        if 'time' in str(ex): raise
                        t = None
                if t: self.store(path, r, t); return None
                self.st.update({k: v for k, v in n0.items() if k not in ('nodes', 'maxdep')}); node = n2 if n2.get('inp') or n2.get('lab') else node
        if len(path) >= self.do:
            self.left.append(dict(path=[[a, bool(b)] for a, b in path], rec=None if f is None else {k: f[0][k] for k in ('box', 'seed', 'radii')}, lab=str(node.get('lab'))[:160], places=pl, vol=2.0 ** -len(path))); return None
        if 'M' not in node:
            q = Q.G.run9(KM, O, env, Q.G.dfm_steps(self.sgn))
            if q is not None: node['M'] = Q.K.tm_of(O, q[1], q[2], 27)
        ax = self.axis(node, path, True)
        if DZ and DZAX and bz is not None and bz is not True and bz.share is not None:
            c = [sum(1 for b, _ in path if b == a) for a in range(3)]; ok = [a for a in range(3) if c[a] < self.v2[a]]
            if ok: ax = max(ok, key=lambda a: float(bz.share[a]) - 0.08 * c[a])
        k, kl, kp = len(self.pieces), len(self.left), len(self.pairs)
        ts = [(self.top(path + [(ax, h)], (KM, O, R.T.kid(KM, env, ax, h))), path + [(ax, h)]) for h in (False, True)]
        if ts[0][0] and ts[1][0] and len(self.pieces) == k and len(self.left) == kl and len(self.pairs) == kp: return '(.node %d %s %s)' % (ax, ts[0][0], ts[1][0])
        for t, p in ts:
            if t: self.store(p, None, t)
        return None


def _true_law(f):
    def g(*a, **k):
        o = PC.LW.lawLbl; PC.LW.lawLbl = _law0
        try: return f(*a, **k)
        finally: PC.LW.lawLbl = o
    return g


DL.leaf, DL.tree = _true_law(DL.leaf), _true_law(DL.tree)


def region(X, path, do):
    X.start = [(int(a), bool(h)) for a, h in path]; X.do = do + len(path); X.dmax = max(24, X.do); X.t0 = time.time(); X.lim = REG; X.pieces = []; X.pairs = []
    X.st = dict(nodes=0, m=0, out=0, ph=0, up=0, ang=0, labs=0, L=0, sz=0, mir=0, certs=0, maxdep=0)
    d = X.solve()
    if d['why'] and not d['why'].startswith('left open'): raise RuntimeError('stop without a list: ' + d['why'][:200])
    return d


def pair(rec, sgn, W):
    KM, O, env = S.G.root_env(S.PC.rec_of(rec), S.G.kits(64, W))
    st = dict(nodes=0, open=0, cut=0, dep={}, why={}, openp=[], diag=[])
    return S.tree(KM, O, env, sgn, ['m', 'ps', 'pc'], 9, st, time.time() + PAIR), st


def main():
    ls, r0, n, rf, od = _a[1], int(_a[2]), int(_a[3]), _a[4], _a[5]; LS = float(_a[6]) if len(_a) > 6 else 3600.0
    rows = [ln.rstrip('\n').split('\t') for ln in open(ls)][r0 - 1:r0 - 1 + n]
    need, rec = {r[0] for r in rows}, {}
    for ln in open(rf):
        i = ln.find('"id": "') + 7; k = ln[i:ln.index('"', i)]
        if k in need: rec[k] = json.loads(ln)
    f = {x: open(os.path.join(od, x + '.jsonl'), 'w') for x in ('lift', 'mixed', 'dz', 'mx', 'own', 'half', 'rest', 'state')}
    PF, old = int(os.environ.get('PFMAX', '0')), {}
    if os.environ.get('CONT'):
        for ln in open(os.environ['CONT']): z = json.loads(ln); old[z['cert_id'], z['lift']] = z
    for r in rows:
        d = rec[r[0]]; lf = r[1]
        if d['lean'][0] != r[4] or d['lean'][2] != r[5] or lf not in d['lifts']: sys.exit('MISMATCH %s' % r)
        k_ = ('oldrun', 'oldok', 'oldskip')          # three counters of fastbox_v1.py that run on from lift to lift within a call: what the lifts before this one left behind
        if (r[0], lf) in START: FB_.ST.update(zip(k_, START[r[0], lf]))
        if os.environ.get('OLD_LOG'): open(os.environ['OLD_LOG'], 'a').write('%s\t%s\t%s\n' % (r[0], lf, ','.join(str(FB_.ST[k]) for k in k_)))
        MK['n'] = dict(own=0, half=0); T0 = time.time(); X = LiftB(dict(d, start=[]), lf, REG, 24); f_ = abs(complex(*[int(v) / 2 ** 64 for v in d['seed']['x0'][2]])); which = 'far' if f_ < FARMAX else 'std'; zc = [complex(*[int(v) / 2 ** 64 for v in w]) for w in d['seed']['x0']]
        cl = min(abs(zc[3] * zc[1]), abs(zc[4] * zc[2]), abs(zc[5] * zc[1] * zc[2])) / max(1., abs(zc[1]), abs(zc[2]))
        if which == 'std' and abs(zc[1]) < FAR2MAX: which = os.environ.get('FAR2PROG', 'far23')
        if which == 'std' and CLU > 0 and cl > CLU: which = 'c123'
        if DZ: set_prog(which)
        q = [([(0, bool(i & 2)), (1, bool(i & 1))], DO0) for i in range(4)]; P, left, cnt = [], [], dict(regions=0, late=0, resist=0, pair=0, pair_failed=0)
        tot = dict(certs=0, ang=0, nodes=0); z = old.get((r[0], lf))
        if z is not None:
            zk = sorted(tuple((int(a), bool(h)) for a, h in x['path']) for x in z['parts'] + z['open'])
            if z['module'] != d['lean'][0] or z['cert'] != d['lean'][2] or z['W'] != X.W or sum((F(1, 2 ** len(k)) for k in zk), F(0)) != 1 or any(b[:len(a)] == a for a, b in zip(zk, zk[1:])): sys.exit('EARLIER LINE NOT USABLE %s' % r)
            P = [dict(x, kind=x.get('kind', 'v6')) for x in z['parts']]; cnt['kept'] = len(P)
            q = [(p, DO0 if len(p) <= 2 else max(3, DO0 - 1)) for p in ([(int(a), bool(h)) for a, h in x['path']] for x in z['open'])]
        if os.environ.get('SHARE'):
            i_, k_ = map(int, os.environ['SHARE'].split('/')); nc = lambda p, a: sum(1 for b, _ in p if b == a)
            while 0 < len(q) < 4 * k_:
                j = min(range(len(q)), key=lambda j: (len(q[j][0]), j)); p, do = q[j]; ax = min((a for a in range(3) if nc(p, a) < X.v2[a]), key=lambda a: (nc(p, a), a), default=None)
                if ax is None: break
                q[j:j + 1] = [(list(p) + [(ax, h)], do) for h in (False, True)]
            left += [dict(path=[[a, bool(h)] for a, h in p], rec=None, lab='other share') for j, (p, _) in enumerate(q) if j % k_ != i_]; q = [x for j, x in enumerate(q) if j % k_ == i_]
        while q:
            path, do = q.pop(0)
            if PF and cnt['pair_failed'] >= PF: left.append(dict(path=[[a, bool(h)] for a, h in path], rec=None, lab='resist', places=X.places(path))); continue
            if time.time() - T0 > LS: left.append(dict(path=[[a, bool(h)] for a, h in path], rec=None, lab='time', places=X.places(path))); continue
            e = region(X, path, do); cnt['regions'] += 1
            for k in tot: tot[k] += e['stats'].get(k, 0)
            P += [dict(path=x['path'], kind='v6', rec=x.get('rec'), tree=x['tree']) for x in e['parts']]
            P += X.pairs; cnt['pair_at_once'] = cnt.get('pair_at_once', 0) + len(X.pairs); X.pairs = []
            for x in e['open']:
                p = [(int(a), bool(h)) for a, h in x['path']]
                if x['lab'] == 'time': cnt['late'] += 1; q.append((p, max(3, DO0 - 1))); continue
                cnt['resist'] += 1; t = None
                MK['dep'] = len(p)
                if x['rec'] and TREE: t, st = pair(x['rec'], X.sgn, X.W)
                if x['rec'] and not t and HALF and len(p) >= HD:
                    KM, O, env = S.G.root_env(S.PC.rec_of(x['rec']), S.G.kits(64, X.W)); w = pc_half(KM, O, env, [], X.sgn); t = ('.leaf', [w]) if w else None
                if t: cnt['pair'] += 1; P.append(pairpart(x['path'], x['rec'], t[0], t[1])); continue
                cnt['pair_failed'] += 1
                ax = min((a for a in range(3) if sum(1 for b, _ in p if b == a) < X.v2[a]), key=lambda a: sum(1 for b, _ in p if b == a), default=2)
                q += [(p + [(ax, h)], 2 if TREE else 3) for h in (False, True)]
        ks = sorted(tuple((int(a), bool(h)) for a, h in x['path']) for x in P + left); vol = sum((F(1, 2 ** len(k)) for k in ks), F(0)); pf = all(b[:len(a)] != a for a, b in zip(ks, ks[1:]))
        whole = vol == 1 and pf; np_ = sum(x['kind'] != 'v6' for x in P); nz = sum(x['kind'] == 'dz' for x in P); nm_ = sum(x['kind'] == 'mx' for x in P); no, nh = sum(x['kind'] == 'pairO' or 1 in x.get('own', []) for x in P), sum(x['kind'] == 'half' for x in P); secs = round(time.time() - T0, 1); P.sort(key=lambda x: [(int(a), bool(h)) for a, h in x['path']])
        base = dict(cert_id=r[0], lift=lf, module=d['lean'][0], ns=d['lean'][1], cert=d['lean'][2], claims=d.get('claims'), chart='factored_mix1', W=X.W)
        res = 'BAD COVER' if not whole else 'open' if left else 'half' if nh else 'own' if no else 'mx' if nm_ else 'dz' if nz else 'mixed' if np_ else 'v6'
        if res == 'v6':
            f['lift'].write(json.dumps(dict(base, ok=True, why=None, parts=[dict(path=x['path'], rec=x['rec'], tree=x['tree']) for x in P], n=len(P), stats=dict(tot, maxdep=max(len(k) for k in ks)), al=True, region=None, secs=secs, places=len(X.X), unit=r[0], open=[],
                                            covered='1', prefix_free=True)) + '\n')
        elif res == 'mx':
            f['mx'].write(json.dumps(dict(base, parts=P, covered=1, prefix_free=True, n_v6=len(P) - np_, n_dz=nz, n_mx=nm_, n_pair=np_ - nz - nm_, form='every sign choice (z)', secs=secs)) + '\n')
        elif res == 'dz':
            f['dz'].write(json.dumps(dict(base, parts=P, covered=1, prefix_free=True, n_v6=len(P) - np_, n_dz=nz, n_pair=np_ - nz, form='every sign choice (z)', secs=secs)) + '\n')
        elif res in ('own', 'half'):
            f[res].write(json.dumps(dict(base, parts=P, covered=1, prefix_free=True, n_v6=len(P) - np_, n_pair=np_, n_own_only=no, n_half=nh, form='own orientation only (zO)' if no and not nh else 'zeta /= 1 closed' + (' (own orientation only)' if no else '') + ', zeta = 1 open on half_open', half_open=[x['path'] for x in P if x['kind'] == 'half'], secs=secs)) + '\n')
        elif res == 'mixed':
            f['mixed'].write(json.dumps(dict(base, parts=P, covered=1, prefix_free=True, n_v6=len(P) - np_, n_pair=np_, secs=secs)) + '\n')
        else:
            f['rest'].write(json.dumps(dict(base, parts=P, open=left, covered=str(vol), prefix_free=pf, result=res, secs=secs)) + '\n')
        cnt.update(prog=which, f=round(f_, 5), e=round(abs(zc[1]), 5), clu=round(cl, 2), inner=X.nin, inner_ok=X.ninok, tight=X.nft, pl=X.npc, pl_ok=X.npcok, deep=X.nin2, deep_ok=X.nin2ok, el=X.nel, el_ok=X.nelok, el_secs=round(X.tel), pre_old=PO_.ST['n'], pre_old_cut=PO_.ST['cut'], old_run=FB_.ST['oldrun'], old_ok=FB_.ST['oldok'], env=FB_.ST['env'], env_new=FB_.ST['env_new']) if EL_ else cnt.update(prog=which)
        f['state'].write(json.dumps(dict(cert_id=r[0], lift=lf, result=res, pieces=len(P), pair=np_ - nz - nm_, dz=nz, mx=nm_, runs=sum(int(x.get('runs') or 0) for x in P), leaves=sum(len(x.get('leaves') or []) for x in P), own_only=no, half=nh, open=len(left), covered=str(vol), secs=secs, **{'c_' + k: v for k, v in cnt.items()}, certs=tot['certs'], blocks=tot['ang'])) + '\n')
        print(r[0], lf, res, 'pieces', len(P), 'pair', np_, 'open', len(left), 'covered', vol, cnt, tot, 'secs', secs, flush=True)
        for g in f.values(): g.flush()
    print('FULL lifts', len(rows), flush=True)


if __name__ == '__main__':
    main()
