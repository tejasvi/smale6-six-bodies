import json
import math
import os
import sys
import time
import traceback
from fractions import Fraction as F

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k1_ang_v6 as B
import k1_pts_v2 as PT
T, K, G, L, mp, A = B.T, B.K, B.G, B.L, B.mp, B.A
CLS = frozenset(int(x) for x in os.environ.get('K1_CLS', '012345'))
ONE, NE1 = any(j < 2 for j in CLS), any(j >= 2 for j in CLS)
REG = dict(diag=True, a0=1251 * 2 ** 73, a1=1411 * 2 ** 73, s0=31 * 2 ** 75) if os.environ.get('REGION') == 'diag3' else None
NEED = 0.95
D40 = T.D40


class Stop(Exception):
    pass


def name(p):
    return ''.join('%d%s' % (a, '+' if b else '-') for a, b in p)


def probe4(KM, O, env, sgn, node):
    S = KM.S
    st = B.up4(sgn, T.UP0)
    R = G.run9(KM, O, env, st)
    if R is None:
        node['why'] = 'W program flag'
        return None
    gr, regof, regs = R

    def rect(k):
        cr, ci, _, rr, ri = G.hd_of(KM, O, regs, regof, k)
        sc = mp.mpf(2) ** (-gr['ex'][k] - S)
        return mp.mpf(cr) * sc, mp.mpf(ci) * sc, mp.mpf(rr) * sc, mp.mpf(ri) * sc
    out = {}
    for k, nm in ((108, 'A2'), (115, 'B2')):
        cr, ci, rr, ri = rect(k)
        out[nm] = (mp.mpc(cr, ci), mp.hypot(rr, ri))
    node['inpU'] = [K.tm_of(O, regof, regs, k) for k in (108, 115, 45, 25)]
    for k, nm in ((91, 'D'), (45, 'M')):
        cr, ci, rr, ri = rect(k)
        c, r = mp.mpc(cr, ci), mp.hypot(rr, ri)
        if abs(c) <= r:
            node['why'] = '%s not away from 0' % nm
            return None
        out[nm] = (c, r / abs(c))
    oms = [G.abs_iv(KM, O, regs, regof, gr, k)[0] for k in range(98, 104)]
    if min(oms) <= 0:
        node['why'] = 'omega not away from 0'
        return None
    c0, _, _, r0, _ = G.F.hull_data(KM, env[2])
    s_lo, s_hi = (c0 - r0) * mp.mpf(2) ** (-S), (c0 + r0) * mp.mpf(2) ** (-S)
    if s_lo <= 0:
        node['why'] = 's range'
        return None
    out.update(o=min(oms), sl=int(mp.floor(s_lo * D40)) - 1, sh=int(mp.ceil(s_hi * D40)) + 1)
    return out


def consts5(KM, O, pb, fac):
    d = T.up_consts(KM, O, pb, fac, False)
    if d is None:
        return None
    d['P1'] = F(0)
    if ONE:
        S0, S1, Az, Bz, mb = d['S0'], d['S1'], d['Az'], d['Bz'], d['mb']
        oq, fr = T.LK.q40(d['om']), (S1 ** 2 / (1 + S1 ** 2)) ** 3
        n1h1, n1l1 = T.dyad(1 + S1 ** 2, True, 60), T.dyad(1 + S0 ** 2, False, 60)
        xh1 = T.root((1 + S1 ** 2) ** 3 * n1h1 ** 3 * Az ** 2 / S0 ** 2, 2, True)
        W1 = ((1 + S1 ** 4) * (xh1 + S1 ** 2 * Bz) / ((1 + S0 ** 2) * n1l1 * oq ** 2)) ** 3 / mb ** 4
        chi1 = T.dyad((1 + S1 ** 2) ** 3 / S0 ** 3, True)
        w01 = max(2 * chi1, T.root(2 * (1 + S1 ** 2) ** 3 * W1, 4, True))
        d.update(n1h1=n1h1, n1l1=n1l1, xh1=xh1, chi1=chi1, w01=w01, W1=W1, P1=T.root(fr * ((w01 + chi1) * W1), 3, True))
    return d


def upq5(d):
    if NE1 and not T.upq(d, False):
        return False
    if ONE:
        S0, S1, Az = d['S0'], d['S1'], d['Az']
        fr = (S1 ** 2 / (1 + S1 ** 2)) ** 3
        return T.upq(d, False) and ((1 + S1 ** 2) ** 3 <= d['chi1'] * S0 ** 3 and 0 <= d['chi1'] and 0 <= d['w01'] and 2 * d['chi1'] <= d['w01'] and
                                    2 * (1 + S1 ** 2) ** 3 * d['W1'] <= d['w01'] ** 4 and fr * ((d['w01'] + d['chi1']) * d['W1']) <= d['P1'] ** 3 and 1 + S1 ** 2 <= d['n1h1'] and
                                    0 < d['n1l1'] <= 1 + S0 ** 2 and (1 + S1 ** 2) ** 3 * d['n1h1'] ** 3 * Az ** 2 <= d['xh1'] ** 2 * S0 ** 2 and 0 <= d['xh1'])
    return True


def pmax5(d):
    return max(([d['P']] if NE1 else []) + ([d['P1']] if ONE else []))


KEY = {109: 'A', 110: 'A', 111: 'A', 112: 'A', 116: 'B', 117: 'B', 118: 'B', 119: 'B', 121: 'M', 122: 'o', 123: 'o', 124: 'o', 125: 'o', 126: 'o', 127: 'o'}


def text5(KM, O, env, sgn, node, Pmax):
    fac = {k: mp.mpf(v) for k, v in T.FAC0.items()}
    qt = T.qt
    for _ in range(7):
        d = consts5(KM, O, node['pb'], fac)
        if d is None or float(pmax5(d)) > Pmax or not upq5(d):
            return None
        R = G.run9(KM, O, env, B.up4(sgn, d))
        if R is None:
            return None
        gr, regof, regs = R
        hds = {k: G.hd_of(KM, O, regs, regof, k) for k, _ in T.UPFM}
        bad = [k for k, kd in T.UPFM if not G.TW.sign_ok(KM.S, hds[k], kd)]
        if not bad:
            rows = ', '.join(G.hull([regof[k]] + list(hds[k])) for k, _ in T.UPFM)
            lf = ('{ exL := %s, shs := %s, rows := [%s], w1r := %s, w1i := %s, XA := %d, YA := %d, w2r := %s, w2i := %s, XB := %d, YB := %d, wDr := %s, wDi := %s, w5r := %s, w5i := %s, t5 := %d, om := %d, sl := %d, sh := %d }') % (
                G.ilist(gr['exlist']), json.dumps([int(x) for x in gr['shs']]), rows, G.num(d['w1r']), G.num(d['w1i']), d['XA'], d['YA'], G.num(d['w2r']), G.num(d['w2i']), d['XB'], d['YB'], G.num(d['wDr']), G.num(d['wDi']),
                G.num(d['w5r']), G.num(d['w5i']), d['t5'], d['om'], d['sl'], d['sh'])
            return ('{ lf := %s, %s }' % (lf, ', '.join('%s := %s' % (k, qt(d[k])) for k in ('Az', 'Bz', 'mb', 'n1h', 'n1l', 'xh', 'chi', 'w0', 'P', 'n1h1', 'n1l1', 'xh1', 'chi1', 'w01', 'P1')))), pmax5(d)
        if any(k not in KEY for k in bad):
            return None
        for k in set(KEY[k] for k in bad):
            fac[k] = fac[k] * mp.mpf('1.15') if k == 'M' else 1 + 3 * (fac[k] - 1)
    return None


def ph5(KM, O, env, sgn, node, P):
    t = T.ph_text(KM, O, env, sgn, node, P)
    return None if t is None else t[:-1] + ' .nil)'


def out_text(KM, O, env, k):
    V, CS = B.V, B.CS
    e = {0: B.S_(V(0), V(1)), 1: B.S_(CS(REG['a0']), V(0)), 2: B.S_(V(1), CS(REG['a1'])), 3: B.S_(CS(REG['s0']), V(2))}[k]
    R = G.run9(KM, O, env, [B.ce(9, e)])
    if R is None:
        return None
    gr, regof, regs = R
    hd = G.hd_of(KM, O, regs, regof, 9)
    if not G.TW.sign_ok(KM.S, hd, 0):
        return None
    return '(.out %d { exL := %s, shs := %s, rows := [%s] })' % (k, G.ilist(gr['exlist']), json.dumps([int(x) for x in gr['shs']]), G.hull([regof[9]] + list(hd)))


class Lift:
    def __init__(self, rec, lift, lim=300.0, dmax=18):
        self.sgn = 1 if lift == 'A' else -1
        self.rec = dict(rec, cls='mix1')
        self.W = int(rec['kit']['W'])
        self.rec['centre'] = L.centre(self.rec)
        self.par = L.TV.Parent(self.rec)
        self.t0, self.lim, self.dmax = time.time(), lim, dmax
        self.v2 = [(int(h) & -int(h)).bit_length() - 1 for h in rec['box']['h']]
        self.st = dict(nodes=0, m=0, out=0, ph=0, up=0, ang=0, labs=0, L=0, sz=0, mir=0, certs=0, maxdep=0)
        self.pieces = []
        E = PT.Env({k: rec[k] for k in ('box', 'seed', 'radii')}, self.W)
        self.kit0 = (E.KM, E.O, E.env)
        X, bb = PT.surface(E, self.sgn, 13)
        rd = 0
        while len(X) < 60 and bb is not None and rd < 3:
            X1, b1 = PT.surface(E, self.sgn, 13, *bb)
            X = np.concatenate([X, X1])
            rd += 1
            if b1 is None or b1 == bb:
                break
            bb = b1
        self.X = X
        self.lo0 = [F(int(rec['box']['pc'][i]) - int(rec['box']['h'][i]), 2 ** 64) for i in range(3)]
        self.hi0 = [F(int(rec['box']['pc'][i]) + int(rec['box']['h'][i]), 2 ** 64) for i in range(3)]

    def places(self, path):
        lo, hi = np.full(3, -1.0), np.full(3, 1.0)
        for a, h in path:
            m = (lo[a] + hi[a]) / 2
            if h:
                lo[a] = m
            else:
                hi[a] = m
        if not len(self.X):
            return 0
        w = (hi - lo) * 0.02
        return int(np.all((self.X >= lo - w) & (self.X <= hi + w), axis=1).sum())

    def box(self, path):
        lo, hi = list(self.lo0), list(self.hi0)
        for a, h in path:
            m = (lo[a] + hi[a]) / 2
            if h:
                lo[a] = m
            else:
                hi[a] = m
        return lo, hi

    def outside(self, path):
        if REG is None:
            return None
        lo, hi = self.box(path)
        a0, a1, s0 = F(REG['a0'], 2 ** 80), F(REG['a1'], 2 ** 80), F(REG['s0'], 2 ** 80)
        if lo[0] > hi[1]:
            return 0
        if hi[0] < a0:
            return 1
        if lo[1] > a1:
            return 2
        if hi[2] < s0:
            return 3
        return None

    def reg_axis(self, path):
        if REG is None:
            return None
        lo, hi = self.box(path)
        a0, a1, s0 = F(REG['a0'], 2 ** 80), F(REG['a1'], 2 ** 80), F(REG['s0'], 2 ** 80)
        w = [hi[i] - lo[i] for i in range(3)]
        cnt = [sum(1 for a, _ in path if a == i) for i in range(3)]
        can = [cnt[i] < self.v2[i] for i in range(3)]
        if lo[0] == hi[1] and cnt[0] + cnt[1] < 16 and (can[0] or can[1]):
            return 0 if can[0] and (w[0] >= w[1] or not can[1]) else 1
        s = [max(a0 - lo[0], hi[0] - min(a1, hi[1]), F(0)) / w[0], max(hi[1] - a1, max(a0, lo[0]) - lo[1], F(0)) / w[1], max(s0 - lo[2], F(0)) / w[2]]
        for i in range(3):
            if not can[i] or (s[i] >= 1 and (cnt[i] >= 7 or s[i] > 1)):
                s[i] = F(0)
        i = int(np.argmax([float(x) for x in s]))
        return i if s[i] >= F(9, 20) else None

    def tick(self, path):
        self.st['nodes'] += 1
        self.st['maxdep'] = max(self.st['maxdep'], len(path))
        if time.time() - self.t0 > self.lim:
            raise Stop('time limit at %s' % name(path))

    def easy(self, kit, path):
        k = self.outside(path)
        if k is not None:
            t = out_text(kit[0], kit[1], kit[2], k)
            if t:
                self.st['out'] += 1
                return t
        t = G.try_m(kit[0], kit[1], kit[2], [], self.sgn)
        if t:
            self.st['m'] += 1
            return '(.m %s)' % t[3:]
        return None

    def axis(self, node, path, exact=False):
        v = np.zeros(3)
        KM = self.kit0[0]
        inp = node.get('inp') or node.get('inpU')
        if inp:
            for z, g in zip(inp, (3.0, 3.0, 4.0, 2.0)):
                v += g * np.minimum(L.relvar(KM, z)[0], 3.0)
        elif 'M' in node:
            v = np.minimum(L.relvar(KM, node['M'])[0], 10.0)
        if not v.any():
            v[len(path) % 3] = 1.0
        v = v / max(v.max(), 1e-300)
        if 'M' in node:
            for ax in range(3):
                v[ax] += 0.5 * sum(1.0 for h in (False, True) if L.mass_closed(KM, G.RT.cres(KM, ax, h, node['M'])))
        r = self.reg_axis(path)
        if r is not None:
            v[r] += 5.0
        if exact:
            ok = [a for a in range(3) if sum(1 for b, _ in path if b == a) < self.v2[a]]
            for a in range(3):
                if ok and a not in ok:
                    v[a] = -1.0
        return int(np.argmax(v))

    def close(self, kit, node):
        KM, O, env = kit
        need = None
        if T.phase(KM, O, env, self.sgn, node) is not None:
            need = node['need']
            node['pb'] = probe4(KM, O, env, self.sgn, node)
            d = consts5(KM, O, node['pb'], {k: mp.mpf(v) for k, v in T.FAC0.items()}) if node['pb'] else None
            if d is not None and float(pmax5(d)) <= NEED * need:
                u = text5(KM, O, env, self.sgn, node, need)
                q = ph5(KM, O, env, self.sgn, node, u[1]) if u is not None else None
                if q is not None:
                    self.st['up'] += 1
                    self.st['ph'] += 1
                    return '(.up %s %s)' % (u[0], q)
        r = B.block6(KM, O, env, self.sgn, CLS, need, node)
        if r is None:
            return None
        if r['sized']:
            q = ph5(KM, O, env, self.sgn, node, max(r['sized'].values()))
            if q is None:
                node['lab'] = 'phase text'
                return None
            self.st['ph'] += 1
        else:
            q = '.nil'
        self.st['ang'] += 1
        self.st['labs'] += r['nls']
        self.st['L'] += r['nll']
        self.st['sz'] += len(r['sized'])
        self.st['mir'] += int(r['mir'])
        return '(.ang %s %s)' % (r['text'], q)

    def par_ok(self, path):
        return len(path) < 22 and any(sum(1 for b, _ in path if b == a) < self.v2[a] for a in range(3))

    def err(self, node):
        inp = node.get('inp') or node.get('inpU')
        if not inp:
            return 1.0
        e = 0.0
        for z in inp:
            r = K.arr(self.kit0[0], z)
            e = max(e, math.hypot(r[2], r[3]) / max(math.hypot(r[0][0], r[1][0]), 1e-300))
        return e

    def tree(self, path, kit, since):
        self.tick(path)
        t = self.easy(kit, path)
        if t:
            return t
        node = dict(depth=len(path))
        t = self.close(kit, node)
        if t:
            return t
        if len(path) >= self.dmax:
            raise Stop('depth at %s: %s' % (name(path), str(node.get('lab'))[:200]))
        if since >= 3 and self.par_ok(path):
            raise Stop('certificate too coarse at %s' % name(path))
        ax = self.axis(node, path)
        KM, O, env = kit
        return '(.node %d %s %s)' % ((ax,) + tuple(self.tree(path + [(ax, h)], (KM, O, T.kid(KM, env, ax, h)), since + 1) for h in (False, True)))

    def fresh(self, path):
        r = self.par.node(path).get('record')
        if r is None:
            return None
        self.st['certs'] += 1
        return r, K.rec_env(r, self.W)

    def top(self, path, kit):
        self.tick(path)
        t = self.easy(kit, path)
        if t:
            return t
        KM, O, env = kit
        node = dict(depth=len(path))
        big = self.reg_axis(path) is not None
        if not big and (self.places(path) or len(path) >= 9):
            t = self.close(kit, node)
            if t:
                return t
            f = self.fresh(path) if path else None
            if f is not None:
                r, k2 = f
                n0 = dict(self.st)
                self.tick(path)
                t = self.easy(k2, path)
                n2 = dict(depth=len(path))
                if not t:
                    t = self.close(k2, n2)
                more = self.par_ok(path)
                if not t and (not more or self.err(n2) < 0.02):
                    try:
                        ax = self.axis(n2, path)
                        t = '(.node %d %s %s)' % ((ax,) + tuple(self.tree(path + [(ax, h)], (k2[0], k2[1], T.kid(k2[0], k2[2], ax, h)), 1) for h in (False, True)))
                    except Stop as ex:
                        if 'time' in str(ex) or not more:
                            raise
                        t = None
                if t:
                    self.pieces.append(dict(path=[[a, bool(b)] for a, b in path], rec={k: r[k] for k in ('box', 'seed', 'radii')}, tree=t))
                    return None
                c = self.st['certs']
                self.st.update(n0, certs=c - 1, nodes=self.st['nodes'])
                node = n2 if n2.get('inp') else node
        if len(path) >= self.dmax:
            raise Stop('depth at %s: %s' % (name(path), str(node.get('lab'))[:200]))
        if 'M' not in node:
            R = G.run9(KM, O, env, G.dfm_steps(self.sgn))
            if R is not None:
                node['M'] = K.tm_of(O, R[1], R[2], 27)
        ax = self.axis(node, path, True)
        k = len(self.pieces)
        ts = []
        for h in (False, True):
            ts.append((self.top(path + [(ax, h)], (KM, O, T.kid(KM, env, ax, h))), path + [(ax, h)]))
        if ts[0][0] and ts[1][0] and len(self.pieces) == k:
            return '(.node %d %s %s)' % (ax, ts[0][0], ts[1][0])
        for t, p in ts:
            if t:
                self.pieces.append(dict(path=[[a, bool(b)] for a, b in p], rec=None, tree=t))
        return None

    def solve(self):
        why = None
        try:
            t = self.top([], self.kit0)
            if t:
                self.pieces.append(dict(path=[], rec=None, tree=t))
        except Stop as ex:
            why = str(ex)
        return dict(ok=why is None, why=why, parts=self.pieces if why is None else [], n=len(self.pieces), stats=self.st, W=self.W, al=ONE, region='diag3' if REG else None,
                    secs=round(time.time() - self.t0, 1), places=len(self.X))


def main():
    inp, out = sys.argv[1], sys.argv[2]
    lim = float(sys.argv[3]) if len(sys.argv) > 3 else 300.0
    dmax = int(sys.argv[4]) if len(sys.argv) > 4 else 18
    n = c = 0
    with open(out, 'a') as g:
        for ln in open(inp):
            if not ln.strip() or ln.startswith('{"header"'):
                continue
            r = json.loads(ln)
            m, ns, cn = r['lean'] if 'lean' in r else (r['module'], r['module'].replace('MixTMCensus', 'MixTMCert', 1), r['cert'])
            for lf in r.get('lifts') or r['lift']:
                n += 1
                base = dict(cert_id=r['id'], lift=lf, module=m, ns=ns, cert=cn, claims=r.get('claims'), chart=r['chart'], unit=r.get('unit'))
                try:
                    d = Lift(r, lf, lim, dmax).solve() if r['chart'] == 'factored_mix1' else dict(ok=False, why='chart ' + r['chart'], secs=0.0, n=0, stats={}, parts=[])
                except Exception as ex:
                    d = dict(ok=False, why='exception %r' % ex, secs=0.0, n=0, stats={}, parts=[], err=traceback.format_exc()[-1200:])
                d.update(base)
                c += bool(d['ok'])
                g.write(json.dumps(d) + '\n')
                g.flush()
                print(r['id'], lf, 'CLOSED' if d['ok'] else 'OPEN', 'pieces', d['n'], d['stats'], 'secs', d['secs'], d.get('why') or '', d.get('err', '')[-900:], flush=True)
    print('K1_TREE9 lifts %d closed %d' % (n, c), flush=True)


if __name__ == '__main__':
    main()
