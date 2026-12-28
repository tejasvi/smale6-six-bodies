import os, sys
os.environ.setdefault('WORDS', '0')
import nfull
from near1 import *
from nfull import mine
import collections, time, multiprocessing as mp
NS = G2['NS']; M_, KT_, W_, inv_, T_, EN_, MQ_, XG_ = (NS[k] for k in ('M', 'KT', 'W', 'inv', 'T', 'EN', 'MQ', 'XG')); mode, half, sgn = G2['mode'], G2['half'], G2['sgn']; ERR = (ZeroDivisionError, OverflowError, ValueError, KeyError, IndexError)

exec(compile('''
_pb_old = piece_b; _s2 = _s2.replace("zip(P[:3], tb['box'])", "zip(_CEN(P), tb['box'])"); exec(compile(open(B_ + 'root0_form_v4.py').read(), 'root0_form', 'exec')); _pb_new = piece_b
def piece_b(tb, P, side, m, first=False, info=None, **k):
    i1 = {}; r = _pb_old(tb, P, side, m, first=first, info=i1, **k)
    if not (r[0] and all(x[2] for x in r[0])): i1 = {}; r = _pb_new(tb, P, side, m, first=first, info=i1, **k)
    if info is not None: info.update(i1)
    return r
''', 'words2', 'exec'), G2)
if os.environ.get('WORDN', '1') == '1': exec(compile(open(os.path.dirname(os.path.abspath(__file__)) + '/nword.py').read(), 'nword', 'exec'), G2)
WIDE = os.environ.get('WIDE', '1') == '1'
if WIDE: exec(compile(open(os.path.dirname(os.path.abspath(__file__)) + '/nwide.py').read(), 'nwide', 'exec'), G2)

_c2 = open(NB + 'CURV2.py').read(); _c2 = _c2[_c2.index('NT_ = int('):_c2.index('SIDE_ = [None]')]; assert _c2.count('< .8 * n') == 1; exec(compile(_c2.replace('< .8 * n', '< .45 * n'), 'phase_phi', 'exec'), G2)

if os.environ.get('ROOT2', '1') == '1':
    _rf0 = G2['root_form']
    def _rf2(Gf):
        S, rho = _rf0(Gf); XG = G2['XG']; l = Fr(XG.lQ(S)); u = Fr(XG.uQ(XG.addE(XG.mul(S, S), XG.neg(Gf))))
        if u > l * l: raise G2['EN'].Fail('root form')
        return S, math.ceil(u * l * G2['D'] / (2 * l * l - u))
    G2['root_form'] = _rf2

def low(x, *es):
    for e in es: x = x + M_(MQ_(e, XG_.gint(0)))
    return x
def bfL(pc, F, sd):
    T_.M.E = pc.E; mono = lambda *e: M_(KT_.mono(*e)); one = W_(1); td = pc.td() if pc.cub else mono(0, 0, 1); it = M_(KT_.IQ) * td; Pl, Mi = one + it, one - it; cl = pc.tb['cls']; w0, w1, c = {0: (Pl, Mi, Mi), 1: (Mi, Pl, Mi), 2: (Mi, Mi, Pl)}[cl]
    al, ph, ep, ya, yb, yd = (F[k] for k in ('al', 'ph', 'ep', 'ya', 'yb', 'yd')); v, C, v2 = mono(1, 1, 0), mono(0, 1, 0), mono(2, 2, 0)
    Q = low(mono(3, 3, 0) * w0, (2, 2, 0), (1, 1, 0)) + w1 * al; ial, iQ = inv_(al), inv_(Q); sg = (lambda x: -x) if sd else (lambda x: x); sq = lambda x: x * x; cb = lambda x: (x * x) * x
    phe = ph * ep; w = C * phe; d25 = al * w; q = Q * inv_(c); d35 = -(q * (mono(0, -1, 0) * ph)); d12 = sg((v * w) * ya); d13 = sg((v * ph) * yb); d23 = sg(d25 * yd)
    x2 = v2 * sq(ial); x3 = mono(2, 4, 0) * sq(c * iQ); c12, c13, c23, c25, c35 = map(cb, (d12, d13, d23, d25, d35))
    o2, o3, x23 = one - x2, one - low(x3, (2, 2, 0), (1, 1, 0)), x2 - x3; Dd = c25 - c35; n5 = (x3 * c12) * o2 - (x2 * c13) * o3 + c23 * x23; iD = inv_((x2 * x3) * Dd); return n5 * iD
def sgA(P, side, m, sharp=True):

    for xt in (False, True):
        G2['XT'][0] = xt
        try:
            pc = NS['Piece'](G2['TB'], list(P), True); T_.M.E = pc.E; F, st = NS['refine'](pc, m, []); q = sgn(NS['bfS'](pc, F, side == 'B')[0].x.g)
            if q: return ('X' if xt else '') + 'S', q
            if sharp:
                q = sgn(bfL(pc, F, side == 'B').x.g)
                if q: return ('X' if xt else '') + 's', q
        except (EN_.Fail,) + ERR: pass
        finally: G2['XT'][0] = False
    if WIDE:
        q = G2['sgnW'](P, side, m)
        if q: return 'Xw', q
    return None
def sgF(P, side):

    G2['FOLDNOW'][0] = True
    try:
        pc = NS['Piece'](G2['TB'], list(P), True); T_.M.E = pc.E
        if float(pc.rho) / G2['D'] > .12: return None
        F, st = NS['refine'](pc, False, [])
        for k, f in (('FS', lambda: NS['bfS'](pc, F, side == 'B')[0]), ('Fs', lambda: bfL(pc, F, side == 'B'))):
            try: q = sgn(f().x.g)
            except (EN_.Fail,) + ERR: q = None
            if q: return k, q
    except (EN_.Fail,) + ERR: pass
    finally: G2['FOLDNOW'][0] = False
    return None
_cs = {}
def signs(P, side):

    k = (G2['CUR'][0], side) + tuple(P); r = _cs.get(k)
    if r is None:
        r = [sgA(P, side, m) for m in (False, True)]; r = [x and x[0] for x in r]
        if None in r:
            f = sgF(P, side)
            if f: r = [f[0], f[0]]
        len(_cs) > 3000 and _cs.clear(); _cs[k] = r
    return r
LAB = G2['_close']; FOLD0 = G2['close_fold']; _fo = {}
def lab(P, side, m):

    r = LAB(P, side, m)
    if r[0]: return r
    if WIDE:
        try: rv, fb = G2['piece_v'](P, side, m)
        except (EN_.Fail, AssertionError) + ERR: rv = [(0, 0, False)]
        if all(x[2] for x in rv): return True, 'V' + fb + ' ' + '/'.join(sorted(set(x[4]['way'] for x in rv))), 0
    k = (G2['CUR'][0], side) + tuple(P)
    if k not in _fo: len(_fo) > 300 and _fo.clear(); _fo[k] = FOLD0(P, side)
    if _fo[k][0]: return _fo[k]
    lw = P[2] - P[5] <= -1; w = ''
    if lw or P[5] * 4 <= 1 + P[2]:
        G2['XT'][0] = True
        try: r2 = LAB(P, side, m)
        finally: G2['XT'][0] = False
        if r2[0]: return True, 'X' + r2[1], 0
    if G2['TB']['cls'] == 0 and P[3] * 16 <= 1 and P[4] * 16 <= 1 and ((P[5] * 256 <= 1) if lw else (P[5] * 4 <= 1 + P[2])):
        k, w = mine(P, m, side, ('D' if lw else '') + 'W')
        if k: return True, k, 0
    return (False, r[1] + ' ; ' + w) + tuple(r[2:])
def closeM(P, side, m):
    if mode(P)[0] == 'out': return True, 'out', 0
    s = signs(P, side)[int(m)]
    return (True, s, 0) if s else lab(P, side, m)
def allok(P, side, op, how='sl'):
    s = signs(P, side); q = [m for m in op if not s[m]]
    return not q or (how != 's' and all(lab(P, side, bool(m))[0] for m in q))

def inside(P, x, hz, hC, ht, t=None):

    cl = lambda c, h, m, H: max(min(c, m + H - h), m - H + h)
    return (cl(x[0], hz, P[0], P[3]), cl(x[1], hC, P[1], P[4]), cl(x[2], ht, P[2], P[5]) if t is None else t, hz, hC, ht)
AM, BM = 13, 11
def probeS(P, side, op, x, tc=0):

    t = lambda a, b: allok(inside(P, x, P[3] / (1 << a), P[4] / (1 << b), P[5] / (1 << tc), P[2] if tc == 0 else None), side, op, 's'); best = None; b = 0; a = 0
    while a <= AM and b <= BM:

        if t(a, b):
            if best is None or a + b < best[0] + best[1]: best = (a, b)
            break
        a, b = a + 1, b + 1
    if best is None: return None
    a, b = best
    while a > 0 and t(a - 1, b): a -= 1
    c = (a, b)
    while b > 0 and t(a, b - 1): b -= 1
    c1 = (a, b); a, b = best
    while b > 0 and t(a, b - 1): b -= 1
    while a > 0 and t(a - 1, b): a -= 1
    c2 = (a, b); return min((c1, c2), key=lambda c: (c[0] + c[1], c))
def probeT(P, side, op, x, free=False):

    def Q(e):
        hz, hC = (Fr(1, 1 << e[0]) if free else min(P[3], Fr(1, 1 << e[0]))), min(P[4], Fr(1, 1 << e[1])); ht = min(P[5], (1 + x[2]) / ((1 << e[2]) + 1)); q = inside(P, x, min(hz, P[3]), hC, ht); return ((Fr(0),) + q[1:3] + (hz, hC, ht)) if free else q
    for st in ((13, 6, 2), (12, 6, 4), (14, 7, 3), (15, 8, 4), (17, 9, 5)):
        if allok(Q(st), side, op): break
    else: return None
    e = list(st)
    for a in (2, 1, 0, 1, 2):
        while e[a] > 0:
            f = list(e); f[a] -= 1
            if Q(f)[3:] == Q(e)[3:]: e = f; continue
            if not allok(Q(f), side, op): break
            e = f
    q = Q(e); return q[3], q[4], q[5], float(q[3] * q[4] * q[5])
def probe0(P, side, op, x):

    for a, b in ((4, 4), (6, 4), (8, 5), (10, 5), (11, 6), (12, 7), (13, 8)):
        hz, hC = min(P[3], Fr(1, 1 << a)), min(P[4], Fr(1, 1 << b))
        if allok(inside(P, x, hz, hC, P[5], P[2]), side, op): return hz, hC, P[5], float(hz * hC * P[5])
    return None
def go(P, op, side, ax, tag): return (0, ax), ax, [(Q, [(lambda r: r if r[0] else tuple(r[:3]) + (None, tag))(closeM(Q, side, bool(m))) for m in op]) for Q in (half(P, ax, -1), half(P, ax, 1))]
DEEP = 1 << int(os.environ.get('DEEP', '26'))
def cutP(P, op, side, par=()):

    if mode(P)[0] == 'flat':
        f0, s1, s2, a_, b_, c_, R_ = G2['loc'](P); eC, et = abs(s1) + abs(a_) + abs(b_) / 2, abs(s2) + abs(c_) + abs(b_) / 2
        if max(eC, et) > P[3]: return go(P, op, side, 1 if eC >= et else 2, None)
    x = (P[0], P[1], P[2]); lw = P[2] - P[5] <= -1; tg = next((y[4] for y in par if len(y) > 4 and y[4]), None); near = G2['CUR'][0] < max(1, len(G2['REGS']) - 1) and abs(P[0]) <= P[3] and P[3] * 256 <= 1; cand = []; cnt = lambda h: math.prod(max(1., float(P[3 + i] / h[i])) for i in range(3))
    s = probeS(P, side, op, x)
    if s is None or s == (0, 0): s2 = probeS(P, side, op, (P[0] + P[3] / 2, P[1] - P[4] / 4, P[2])); s = s2 or s
    if s and s != (0, 0): h = (P[3] / (1 << s[0]), P[4] / (1 << s[1]), P[5]); cand.append((cnt(h) * (2. if near else 1.), h, 'S'))
    for c in (1, 2, 3, 4):
        if cand and cand[0][0] <= 2 ** (c + 1): break
        s = probeS(P, side, op, x, c)
        if s: h = (P[3] / (1 << s[0]), P[4] / (1 << s[1]), P[5] / (1 << c)); q = (cnt(h) * (2. if near else 1.), h, 'S'); cand = [min(cand + [q], key=lambda v: v[0])]
    if near or not cand or cand[0][0] > 64:
        T = None
        if lw and P[5] * 64 <= 1:
            T = probe0(P, side, op, x)
            if T: cand.append((cnt(T[:3]), T[:3], 'Z'))
        if not T:
            if tg and tg[0] == ('N' if near else 'T') and abs(float(P[1]) - tg[1][1]) < .13 and .45 < float(1 + P[2]) / (1 + tg[1][2]) < 2.2 and any(float(P[3 + i]) > 1.5 * tg[2][i] for i in (0, 1, 2)): T = tuple(Fr(v) for v in tg[2]) + (tg[3],)
            else:
                T = probeT(P, side, op, (Fr(0),) + x[1:] if near else x, near); tg = ('N' if near else 'T', [float(v) for v in x], [float(v) for v in T[:3]], T[3]) if T else None
            if T: cand.append((cnt(T[:3]), T[:3], 'T'))
    if lw and P[5] * DEEP <= 1 and not any(c[2] == 'Z' for c in cand) and (near or not (cand and cand[0][2] == 'S' and cand[0][0] <= 64)) and (P[4] * 512 > 1 or P[3] * 131072 > 1):
        return go(P, op, side, 1 if P[4] * 64 >= P[3] * 8192 and P[4] * 512 > 1 or P[3] * 131072 <= 1 else 0, None)
    if not cand:
        r = (float(P[3]) * 8192, float(P[4]) * 64, 0. if lw and P[5] * (1 << 20) <= 1 else (1.5 if lw else float(P[5] * 8 / (1 + P[2])))); return go(P, op, side, max(range(3), key=lambda a: r[a]), None)
    if near:
        tt = [c for c in cand if c[2] in ('T', 'Z')]
        if tt: cand = [min(tt, key=lambda c: c[0])]
        if tt and float(P[3] / cand[0][1][0]) > 1.5: return go(P, op, side, 0, tg)
    v, h, k = min(cand, key=lambda c: c[0]); r = [float(P[3 + i] / h[i]) for i in range(3)]; ax = max(range(3), key=lambda i: (r[i], -i))
    if r[ax] < 1.5:
        kid = {a: go(P, op, side, a, tg) for a in ((0, 1) if k == 'S' else (0, 1, 2))}; ax = max(kid, key=lambda a: (sum(y[0] for _, c in kid[a][2] for y in c), -a)); return kid[ax]
    return go(P, op, side, ax, tg)
def closeN(P, side, m): return closeM(P, side, m)
G2['close'], G2['best_cut'] = closeN, cutP
def main():
    tube, side, outf, Dp, np_ = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5]); TL = float(os.environ.get('TLIM', '1e9')); t0 = time.time(); phi = sys.argv[6] if len(sys.argv) > 6 else None; old = {}
    if os.environ.get('RES') == '1' and os.path.exists(outf):
        for l in open(outf):
            try: r = json.loads(l); old[r['path']] = r
            except ValueError: pass
        phi = outf + '.phi'
    e = load(tube, side, phi); print('regions', len(G2['REGS']), 'fold fitted within', e, flush=True)
    if not old: json.dump(dict(regs=[[str(lo), str(hi), {'%d,%d' % k: str(v) for k, v in f.items()}] for lo, hi, f in G2['REGS']]), open(outf + '.phi', 'w'))
    G2['CUR'][0] = 0; rt = G2['roots'](); wk = G2['work_c']
    if os.environ.get('ROOT0'): rt = [tuple(Fr(v) for v in os.environ['ROOT0'].split())]
    PRT = 1 << int(os.environ.get('PRT', '10'))
    jobs = []; lv = opn = ev = 0; tot = collections.Counter(); why = collections.Counter(); vo = 0.; sec = 0.
    if old:
        todo = [('%d:' % i, r) for i, r in enumerate(rt)]
        while todo:
            p, P = todo.pop(); r = old.get(p)
            if r is None: jobs.append((p, P, (None, None), side, Dp, None)); continue
            P = tuple(Fr(v) for v in r['P']); r['seen'] = 1
            if 'ax' in r and os.environ.get('PRUNE') == '1' and int(p.split(':')[0]) < max(1, len(G2['REGS']) - 1) and P[2] - P[5] <= -1 and P[5] * PRT <= 1: jobs.append((p, P, (None, None), side, Dp, None)); r['drop'] = 1; continue
            if 'ax' in r:
                for s, d in ((-1, '0'), (1, '1')): todo.append((p + '%d%s' % (r['ax'], d), half(P, r['ax'], s)))
            elif not r['ok']: jobs.append((p, P, (None, None), side, Dp, None)); r['drop'] = 1
        keep = [{k_: v for k_, v in r.items() if k_ != 'seen'} for r in old.values() if 'drop' not in r and 'seen' in r]; f = open(outf + '.new', 'w')
        for r in keep: f.write(json.dumps(r) + '\n'); ev += 1; lv += 'ax' not in r
        os.replace(outf + '.new', outf); print('goes on: %d nodes kept, %d leaves, %d open ends' % (len(keep), lv, len(jobs)), flush=True)
    else: f = open(outf, 'w'); jobs = [('%d:' % i, r, (None, None), side, Dp, None) for i, r in enumerate(rt)]
    with mp.get_context('fork').Pool(np_, G2['init'], (tube,)) as pool:
        pend = collections.deque(pool.apply_async(wk, (j,)) for j in jobs)
        while pend and time.time() - t0 < TL:
            r = pend.popleft()
            if not r.ready():
                r.wait(.01)
                if not r.ready(): pend.append(r); continue
            rec, ch = r.get(); ev += 1; f.write(json.dumps(rec) + '\n'); sec += rec.get('s', 0)
            if not ch:
                lv += 1
                if not rec['ok']: opn += 1; vo += float(Fr(rec['P'][3]) * Fr(rec['P'][4]) * Fr(rec['P'][5])); why[' | '.join(str(x)[:40] for x in rec['why'])] += 1
                tot[' / '.join((x or 'open').split(' ')[0] for x in rec['how'])] += 1
            pend.extend(pool.apply_async(wk, (j,)) for j in ch)
            if ev % 400 == 0: f.flush(); print('nodes', ev, 'leaves', lv, 'open', opn, 'pending', len(pend), 'sec %.0f' % (time.time() - t0), flush=True)
        left = len(pend); pool.terminate()
    f.close(); print('DONE nodes', ev, 'leaves', lv, 'open', opn, 'share of volume open %.2e' % vo, 'left', left, 'sec %.0f' % (time.time() - t0), 'node seconds %.0f' % sec); print(tot.most_common(16)); print(why.most_common(8))
if __name__ == '__main__': main()
