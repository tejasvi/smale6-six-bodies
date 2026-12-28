""
import json, math, os, sys, time
from fractions import Fraction as Fr
AV = list(sys.argv); sys.path.insert(0, '@KIT@/kb/src/s42/sz/py'); sys.argv = ['x', 'none']
import sz_exact_v12 as Z  # noqa: E402
sys.argv = AV; G, T, SC = Z.G, Z.T, Z.SC
V = lambda i: ['var', i]  # noqa: E731
mul, add, sub, neg = (lambda a, b: ['mul', a, b]), (lambda a, b: ['add', a, b]), (lambda a, b: ['sub', a, b]), (lambda a: ['neg', a])
ONE = ['cst', SC, 0]; CI = ['cst', 0, SC]


def steps(sgn):
    """P1SZE.pS (slots 9 .. 34)"""
    c = ['cst', sgn * SC, 0]; ce = lambda s, x: dict(slot=s, kind='ce', x=x); rc = lambda s, i: dict(slot=s, kind='rcp', x=i)  # noqa: E731
    return [ce(9, mul(mul(V(2), V(2)), V(2))), ce(10, mul(CI, V(9))), ce(11, sub(ONE, V(10))), rc(12, 11), rc(13, 1), ce(14, mul(neg(add(mul(add(ONE, V(10)), V(12)), mul(V(0), V(3)))), V(13))),
            ce(15, mul(V(3), V(3))), ce(16, mul(V(14), V(14))), ce(17, mul(V(4), V(4))), ce(18, mul(V(5), V(5))), ce(19, mul(V(17), V(4))), ce(20, mul(V(18), V(5))), rc(21, 17), rc(22, 18), ce(23, sub(V(19), V(20))), rc(24, 23),
            ce(25, mul(mul(mul(V(6), V(6)), V(6)), sub(V(15), ONE))), ce(26, mul(mul(mul(V(7), V(7)), V(7)), sub(V(16), ONE))), ce(27, mul(mul(mul(V(8), V(8)), V(8)), sub(V(16), V(15)))), ce(28, mul(V(19), V(20))),
            ce(29, mul(mul(c, add(sub(mul(V(19), V(25)), mul(V(20), V(26))), mul(V(28), V(27)))), V(24))), ce(30, mul(mul(V(28), add(sub(V(25), V(26)), V(27))), V(24))), ce(31, add(ONE, add(mul(V(0), V(21)), mul(V(1), V(22))))),
            ce(32, mul(mul(V(31), V(31)), V(31))), ce(33, mul(V(30), V(30))), ce(34, mul(V(32), V(33)))]


ROWS = (0, 1, 2, 29, 34)
lo1 = lambda a, b: max(Fr(0), a, -b)  # noqa: E731


def dy(x, n=12, up=False):
    """short dyadic below (above) the float x"""
    if x == 0: return Fr(0)
    m, e = math.frexp(abs(x)); s = m * 2 ** n; k = (math.ceil if (up == (x > 0)) else math.floor)(s); r = Fr(int(k)) * Fr(2) ** (e - n); return r if x > 0 else -r


def choose(R):
    """data of the leaf from the five rectangles: (dict, room) or (None, room, why)"""
    R2, R3, Rs, Rm, Rq = R
    if not (Rs[0] > 0 and R2[0] >= 0 and R3[0] >= 0): return None, 0.0, 's or masses'
    ml, mh = max(Fr(0), Rm[0]), Rm[1]; Ml, Mh = 1 + R2[0] + R3[0], 1 + R2[1] + R3[1]
    if mh <= 0: return None, 0.0, 'mu negative'
    c = dy(float(max((1 + Rs[0] ** 2) / Rs[0], (1 + Rs[1] ** 2) / Rs[1])) * (1 + 1e-9), 16, True); d = min(Fr(1, 2), dy(float(Rs[1] / (1 + Rs[1] ** 2)) * (1 + 1e-9), 16, True)) if Rs[1] <= 1 else Fr(1, 2)
    if not (1 + Rs[0] ** 2 <= c * Rs[0] and 1 + Rs[1] ** 2 <= c * Rs[1] and (d >= Fr(1, 2) or Rs[1] <= 1 and Rs[1] <= d * (1 + Rs[1] ** 2))): return None, 0.0, 'range of s'
    h = mh + Mh; g = dy(max(float((d ** 2 * h + 2 * c * mh) / 3), math.sqrt(float((2 * d * h * mh + c ** 2 * mh ** 2) / 3)), float(h * mh ** 2) ** (1 / 3)) * (1 + 1e-6), 16, True); w = ml + Ml - g
    if w <= 0: return None, 1e-9 * float((ml + Ml) / g), 'k0'
    kl = min(R2[0] + R3[0] + R2[0] * R3[0], 3 * w * (ml + Ml) - Mh * mh)
    if kl < 0: return None, 1e-8 * float((3 * w * (ml + Ml)) / (Mh * mh)), 'k0 A'
    kl = dy(float(kl) * (1 - 1e-9), 20) if kl > 0 else Fr(0)
    l2 = lo1(Rq[0], Rq[1]) ** 2 + lo1(Rq[2], Rq[3]) ** 2; u2 = max(Rq[0] ** 2, Rq[1] ** 2) + max(Rq[2] ** 2, Rq[3] ** 2); ql = dy(math.sqrt(float(l2)) * (1 - 1e-6), 20) if l2 > 0 else Fr(0); qh = dy(math.sqrt(float(u2)) * (1 + 1e-6), 20, True); best = None
    room = lambda t: float((Ml * ml + kl + t * w) ** 3 / (qh * (mh + Mh + t)))  # noqa: E731
    cand = [(room(Fr(0)), Fr(0), Fr(1, 2), Fr(0))]
    if ql > 0:
        ka = None
        if Rq[1] <= 0: ka, ta = Fr(0), Fr(4, 7)
        else:
            lo = lo1(Rq[2], Rq[3])
            if lo > 0:
                ka = dy(float(Rq[1] / lo) * (1 + 1e-9), 20, True); ta = dy(math.tan((math.pi / 2 - math.atan(float(ka))) / 3) * (1 - 1e-5), 16)
        if ka is not None and ta > 0 and 3 * ta ** 2 < 1 and ka * (3 * ta - ta ** 3) < 1 - 3 * ta ** 2 and Rq[1] <= ka * lo1(Rq[2], Rq[3]):
            V0 = float(ta) ** 3 * float(ql) / (1 + float(ta) ** 2) ** 1.5; a, b = 0.0, 1.0; f = lambda t: t ** 3 * (float(d) ** 3 * t + float(mh)) ** 2  # noqa: E731
            while f(b) < V0: b *= 2
            for _ in range(80): m = (a + b) / 2; a, b = (m, b) if f(m) < V0 else (a, m)
            for i in (1.0, .7, .5, .35, .25, .15, .1, .05):
                t = dy(a * i * (1 - 1e-6), 20)
                if t > 0: cand.append((room(t), t, ta, ka))
    cand.sort(key=lambda x: -x[0])
    for r, t1, ta, ka in cand:
        if r <= 1: break
        x = dict(c=c, d=d, g=g, t1=t1, ta=ta, ka=ka, kl=kl, ql=ql, qh=qh)
        if ok(x, R): return x, r, ''
    return None, cand[0][0], 'room %.3g' % cand[0][0]


def ok(x, R):
    """= P1SZE.szOK"""
    R2, R3, Rs, Rm, Rq = R; c, d, g, t1, ta, ka, kl, ql, qh = (x[k] for k in ('c', 'd', 'g', 't1', 'ta', 'ka', 'kl', 'ql', 'qh')); ml = max(Fr(0), Rm[0]); Ml, Mh = 1 + R2[0] + R3[0], 1 + R2[1] + R3[1]; w = ml + Ml - g; mh = Rm[1]
    return (0 < Rs[0] and 0 <= R2[0] and 0 <= R3[0] and 0 <= c and 0 <= d and 1 + Rs[0] ** 2 <= c * Rs[0] and 1 + Rs[1] ** 2 <= c * Rs[1] and (d >= Fr(1, 2) or Rs[1] <= 1 and Rs[1] <= d * (1 + Rs[1] ** 2)) and 0 <= kl <= R2[0] + R3[0] + R2[0] * R3[0] and 0 <= ql and 0 <= qh and 0 < g and 0 <= t1 and 0 <= ka
            and ql ** 2 <= lo1(Rq[0], Rq[1]) ** 2 + lo1(Rq[2], Rq[3]) ** 2 and max(Rq[0] ** 2, Rq[1] ** 2) + max(Rq[2] ** 2, Rq[3] ** 2) <= qh ** 2 and d ** 2 * (mh + Mh) + 2 * c * mh <= 3 * g and 2 * d * (mh + Mh) * mh + c ** 2 * mh ** 2 <= 3 * g ** 2 and (mh + Mh) * mh ** 2 <= g ** 3
            and 0 < w and Mh * mh + kl <= 3 * w * (ml + Ml) and qh * (mh + Mh + t1) < (Ml * ml + kl + t1 * w) ** 3
            and (t1 == 0 or (0 < ta and 3 * ta ** 2 < 1 and ka * (3 * ta - ta ** 3) < 1 - 3 * ta ** 2 and Rq[1] <= ka * lo1(Rq[2], Rq[3]) and (t1 ** 3 * (d ** 3 * t1 + mh) ** 2) ** 2 * (1 + ta ** 2) ** 3 < ta ** 6 * ql ** 2)))


zI = lambda v: '(Int.ofNat (nat_lit %d))' % v if v >= 0 else '(Int.negSucc (nat_lit %d))' % (-v - 1)  # noqa: E731
zN = lambda v: '(nat_lit %d)' % v  # noqa: E731
qt = lambda q: str(q.numerator) if q.denominator == 1 else '(%d / %d)' % (q.numerator, q.denominator)  # noqa: E731


def leaf(KM, K, O, env, path, sgn):
    """(text or None, room, why)"""
    e9 = [T.ccast(KM, K, z) for z in env[:9]]; st = steps(sgn); ref = {i: Z.cen(K, z) for i, z in enumerate(e9)}
    try:
        Z.EL.run_pt(st, ref); gr = Z.GR.grade_lean(st, 9, ref, ix={i: 0 for i in range(9)}); kins, regof = Z.KC.compile_prog(gr['gsteps'], 9); rg, f, ff = Z.TW.run_kins(K, O, list(e9), [tuple(x) for x in kins])
    except Exception as e:  # noqa: BLE001
        return None, (0.0, 0.0, None), 'run %r' % e
    if not f: return None, (0.0, 0.0, None), 'division, step %s' % (ff,)
    exl = [int(v) for v in gr['exlist']]; hd = {k: Z.KG3.hd_of(K, O, rg, regof, k) for k in ROWS}; R = [Z.rcb(K, 0 if k < 9 else exl[k], hd[k]) for k in ROWS]; m = R[3]
    if m[2] > 0 or m[3] < 0 or m[1] <= 0: x, room, why = dict.fromkeys(('c', 'd', 'g', 't1', 'ta', 'ka', 'kl', 'ql', 'qh'), Fr(0)), 1e9, 'sign'
    else:
        x, room, why = choose(R); w = float(m[3] - m[2]); face = float(R[2][1]) > 1 - 1e-12; sg_ = 0.0 if face or w <= 0 else min(.999, abs(float(m[2] + m[3])) / w)
        if x is None: return None, (room, sg_, face), why
    rows = ', '.join('(%s, %s, %s, %s, %s, %s)' % (zN(regof[k]), zI(int(hd[k][0])), zI(int(hd[k][1])), zN(int(hd[k][2])), zN(int(hd[k][3])), zN(int(hd[k][4]))) for k in ROWS)
    return '{ path := %s, exL := [%s], shs := [%s], rows := [%s], %s }' % (G.lpath(path), ', '.join(zI(v) for v in exl), ', '.join(zN(int(v)) for v in gr['shs']), rows, ', '.join('%s := %s' % (k, qt(x[k])) for k in ('c', 'd', 'g', 't1', 'ta', 'ka', 'kl', 'ql', 'qh'))), room, why


SF = int(os.environ.get('SZ_SF', '8')); AB = os.environ.get('SZ_ABORT', '0') == '1'        # SZ_ABORT=1: give up at the first box that stays open at the greatest depth


def cost(q):
    """expected boxes below an open box: q = (room, sign ratio, face)"""
    return min(max(q[0], 1e-14) ** -.5, max(q[1], 1e-14) ** -1.0)


def part_leaves(rec, lift, DM=6, TL=600.0, KD=5):
    t0 = time.time(); ks = G.kits(64, 192); K = ks[KD]; O = G.C.rops(K); sgn = 1 if lift == 'A' else -1; c = dict(pc=rec['box']['pc'], h=rec['box']['h'], x0=rec['seed']['x0'], y0=rec['seed']['Y0'], rR=rec['radii']['rR'], rI=rec['radii']['rI']); KM, OM, env = G.root_env(c, ks); st = dict(n=0, open=None, room=1e99, depth=0, share=0.0)

    def go(env, path, tried):
        if AB and st['open']: return None
        if time.time() - t0 > TL: st['open'] = st['open'] or 'time at %s' % path; st['share'] += 2.0 ** -len(path); return None
        if tried is None: tried = leaf(KM, K, O, env, path, sgn); st['n'] += 1
        tx, room, why = tried
        if tx: st['room'] = min(st['room'], room); st['depth'] = max(st['depth'], len(path)); st['sign'] = st.get('sign', 0) + (why == 'sign'); return '.leaf', [tx]
        if len(path) >= DM: st['open'] = st['open'] or '%s at %s' % (why, path); st['share'] += 2.0 ** -len(path); st.setdefault('boxes', []).append(path); return None
        best = None; face = tried[1][2]; ns = sum(1 for a, _ in path if a == 2)
        for ax in ((2, 0, 1) if face is not False else (0, 1, 2)):
            ch = []
            for half in (False, True):
                e = [G.RT.cres(KM, ax, half, z) for z in env]; p2 = path + [[ax, half]]; ch.append((e, p2, leaf(KM, K, O, e, p2, sgn))); st['n'] += 1
            key = -sum(0.0 if x[2][0] else cost(x[2][1]) for x in ch); done = sum(1 for x in ch if x[2][0])
            if face and ax == 2 and done == 1 and ns < SF: key = 1.0
            if best is None or key > best[0]: best = (key, ax, ch)
            if done == 2 or key > 0: break
        _, ax, ch = best; r = [go(*x) for x in ch]
        if None in r: return None
        return '(.node %d %s %s)' % (ax, r[0][0], r[1][0]), r[0][1] + r[1][1]
    r = go(env, [], None); return dict(obox=st.get('boxes', [])[:400], tree=r[0] if r else None, leaves=r[1] if r else [], open=None if r else st['open'], room=st['room'], runs=st['n'], depth=st['depth'], sign=st.get('sign', 0), share=st['share'], secs=round(time.time() - t0, 1))


if __name__ == '__main__':
    f, out, M, R, DM, TL = AV[1], AV[2], int(AV[3]), int(AV[4]), int(AV[5]), float(AV[6]); bad = set(); num = {}
    with open(out, 'a') as o:
        for n, l in enumerate(open(f)):
            if AB:
                k = l[:0]; i = l.find('"constant"'); k = l[i:i + 60] + l[l.find('"lift"'):][:12]; n = num.setdefault(k, len(num))        # abort mode: all parts of a lift go to one process
            if n % M != R: continue
            d = json.loads(l); d.setdefault('rec', {k: d.get(k) for k in ('box', 'seed', 'radii', 'orders', 'kit')})
            try: q = part_leaves(d['rec'], d['lift'], DM, TL) if not AB or (d.get('constant'), d['lift']) not in bad else dict(open='left out, another part of the lift is open', leaves=[], tree=None, room=0, runs=0, depth=0, secs=0)
            except Exception as e: q = dict(open='ERROR %r' % e, leaves=[], tree=None, room=0, runs=0, depth=0, secs=0)  # noqa: BLE001
            if q['open']: bad.add((d.get('constant'), d['lift']))
            o.write(json.dumps(dict({k: v for k, v in d.items() if k not in ('rec', 's1', 'sz', 'box', 'seed', 'radii', 'orders', 'kit')}, **q)) + '\n'); o.flush(); print(n, d.get('constant'), d['lift'], d.get('part'), 'OPEN share %.5f %s' % (q.get('share', 1), q['open']) if q['open'] else 'CLOSED leaves %d sign %d depth %d room %.3g' % (len(q['leaves']), q['sign'], q['depth'], q['room']), 'runs', q['runs'], q['secs'], flush=True)
