pass
import json, math, os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import Counter
from fractions import Fraction as Fr
from multiprocessing import Pool
import numpy as np
import pkchart_v4 as C, up_filter_v3 as UF, charts_c5_v3 as CC, c5_start_v1 as S
_cert = C.cert
def cert_(*a):
    try: return _cert(*a)
    except (OverflowError, ValueError, np.linalg.LinAlgError): return None, float('inf'), None, a[3]
C.cert = cert_
ST = tuple(int(x) for x in os.environ.get('C5SET', '6,3,8,6').split(','))

def widest(name, p, h):
    pass
    w = {'U': (4 * h[0] / max(p[0], 1.), 8 * h[1] / max(p[1], .3), .6 * h[2]), 'K0': (6 * h[0] / max(p[0], .5), 8 * h[1] / max(p[1], .4), .6 * h[2])}.get(name) or (18 * h[0] / max(p[0], .6), 10 * h[1] / max(p[1], .35), .6 * h[2]); return max(range(3), key=lambda k: w[k])

def ax_tube(K, name, p, h, z, w):
    q = [max(C.cert(K, *C.child(p, h, k, s), z)[1] for s in (0, 1)) for k in range(3)]; k = min(range(3), key=lambda i: q[i]); return k if q[k] < min(1e3, .9 * w) else widest(name, p, h)

def ax_excl(e, V, K, name, p, h, z, w):
    pass
    if any(v is None for v in V.values()): return widest(name, p, h)
    pts = list(V); n = len(V[pts[0]]); f = lambda S: min(min(abs(V[s][k]) for s in S) / max(max(abs(V[s][k]) for s in S), 1e-300) for k in range(n)); cur = f(pts); q = [min(f([s for s in pts if s[k] in (0, side)]) for side in (-1, 1)) for k in range(3)]; k = max(range(3), key=lambda i: q[i])
    if cur < .25 and q[k] > 1.15 * cur: return k
    return ax_tube(K, name, p, h, z, w)

def one(job):
    pass
    name, sec, lab, p0, x, p, h, quick = job; C.LN.set_sc(96); ch = S.chart(name, sec, ST); K = ch.KJ; p0, p, h = np.array(p0), np.array(p), np.array(h); x = np.array([complex(*q) for q in x]); t = time.time()
    z = K.zero(p, x)[0] if np.max(np.abs(p - p0)) == 0 else UF.follow(K, p0, x, p)[0]
    if z is None: return False, dict(why='zero lost'), None, widest(name, p, h), time.time() - t
    zz = [[v.real, v.imag] for v in z]; c, w, rho, _ = C.cert(K, p, h, z)
    if c is None: return False, dict(why='tube %.3g' % w), zz, ax_tube(K, name, p, h, z, w), time.time() - t
    T = UF.table(ch.exs, K, p, h, z); R = UF.plan(ch.exs, T, .03, UF.score_m)[0] if T else []; r, why = None, 'exclusion cannot hold'
    if R:
        r, why, _ = C.solve(ch, p, h, z, z[:2])
        if r is not None: return True, dict(route=r['route'], margin=round(float(r['margin']), 3), worst=round(float(r['worst']), 3), nmult=len(r['mult'])), zz, 0, time.time() - t
    if name == 'U':
        c2 = S.chart('T2', sec, ST)
        if c2 is not None:
            r, w2, _ = C.solve(c2, p, h, z, z[:2])
            if r is not None: return True, dict(route=r['route'], margin=round(float(r['margin']), 3), worst=round(float(r['worst']), 3), nmult=len(r['mult']), chart='T2', sign=1 if r['atoms'][-1][1][0] == 'mul' else -1), zz, 0, time.time() - t
    return False, dict(why=str(why)[:140]), zz, ax_excl(ch.exs[0], T[0], K, name, p, h, z, w) if T else widest(name, p, h), time.time() - t

def pair_rows_A(cell):
    pass
    f = os.path.join(S.ST, 'PAIR_BOXES_A_C5_v1.tsv'); out = {}
    if not os.path.exists(f): return out
    for l in open(f):
        q = l.rstrip('\n').split('\t')
        if q[0] == str(cell):
            for z in q[4].split(): out.setdefault(z, []).append(tuple((Fr(q[i]), Fr(q[i + 1])) for i in (5, 7, 9)))
    return out

def covered_A(fam, p, h, boxes, b):
    pass
    r0, r1 = max(p[1] - h[1], b['dl'][0]), min(p[1] + h[1], b['dl'][1]); l0, l1 = b['lam']
    if fam == 'U':
        up = lambda x: Fr(math.ceil(float(x) ** (1 / 3) * (1 + 1e-12) * 2 ** 40), 2 ** 40); lo = lambda x: Fr(math.floor(float(x) ** (1 / 3) * (1 - 1e-12) * 2 ** 40), 2 ** 40); l0, l1 = max(l0, lo(max(p[0] - h[0], 0) * r0)), min(l1, up((p[0] + h[0]) * r1))
    elif fam == 'K0': l0, l1 = max(l0, p[0] - h[0]), min(l1, p[0] + h[0])
    else: return False
    B = [(l0, l1), (max(r0 ** 5, b['d'][0]), min(r1 ** 5, b['d'][1])), (p[2] - h[2], p[2] + h[2])]
    if B[0][0] >= B[0][1] or B[1][0] >= B[1][1]: return False
    near = [q for q in boxes if all(q[i][0] < B[i][1] and q[i][1] > B[i][0] for i in range(3))]
    if not near: return False
    cut = [sorted({B[i][0], B[i][1]} | {v for q in near for v in q[i] if B[i][0] < v < B[i][1]}) for i in range(3)]
    return all(any(all(q[i][0] <= c[i][0] and c[i][1] <= q[i][1] for i in range(3)) for q in near) for c in ((x, y, w) for x in zip(cut[0], cut[0][1:]) for y in zip(cut[1], cut[1][1:]) for w in zip(cut[2], cut[2][1:])))

def pname(bits): return ''.join('xyz'[k] + b for k, b in enumerate(bits) if b)

def pair_rows(b):
    pass
    f = os.path.join(S.ST, 'PAIR_BOXES_ALL_v1.tsv'); out = []
    if not os.path.exists(f): return out
    (l0, l1), (e0, e1), (v0, v1) = b['lam'], b['dl'], b['vu']
    for l in open(f):
        q = l.rstrip('\n').split('\t')
        if q[0] == 'record' or int(q[3]) != b['sec']: continue
        k0, k1, w0, w1, r0, r1 = [Fr(v) for v in q[5:11]]
        if w0 < v1 and w1 > v0 and r0 < e1 and r1 > e0 and k0 * max(r0, e0) < l1 ** 3 and k1 * min(r1, e1) > l0 ** 3: out.append(dict(name=q[0], curve=q[2], zeros=q[4], box=((k0, k1), (r0, r1), (w0, w1))))
    return out

def follow_all(job):
    pass
    sec, lab, p0, x, p = job; C.LN.set_sc(96); K = S.chart('U', sec, ST).KJ; z = UF.follow(K, np.array(p0), np.array([complex(*q) for q in x]), np.array(p))[0]; return lab, None if z is None else [[v.real, v.imag] for v in z]

def pair_labels(P, sec, an, Z, rows, b, log):
    pass
    out = {}; l3 = (float(b['lam'][0]) ** 3, float(b['lam'][1]) ** 3); cl = lambda v, a, c: min(max(v, float(a)), float(c))
    for cv in sorted({r['curve'] for r in rows}):
        R = [q for q in rows if q['curve'] == cv]; R = R[::max(1, len(R) // 4)][:4]; pts = []
        for r in R:
            (k0, k1), (r0, r1), (w0, w1) = [(float(x), float(y)) for x, y in r['box']]
            for a in (.2, .5, .8):
                for c in (.2, .5, .8):
                    k, v = k0 + a * (k1 - k0), cl(w0 + c * (w1 - w0), *b['vu']); d = cl((l3[0] + l3[1]) / 2 / k, max(r0, b['dl'][0]), min(r1, b['dl'][1]))
                    if d > 0 and l3[0] <= k * d <= l3[1]: pts.append([k, d, v])
        res = P.map(follow_all, [(sec, lab, an, x, p) for p in pts for lab, x in Z], chunksize=4); got = []
        for n, p in enumerate(pts):
            V = [(lab, np.array([complex(*q) for q in x])[2:7]) for lab, x in res[20 * n:20 * n + 20] if x is not None]
            if len(V) < 18: continue
            q = sorted((float(np.max(np.abs(V[i][1] - V[j][1])) / np.max(np.abs(V[i][1]))), V[i][0], V[j][0]) for i in range(len(V)) for j in range(i)); got.append((q[0][0], q[1][0], frozenset(q[0][1:]), p))
        got.sort(key=lambda g: g[0]); g = got[0] if got else None
        if g and g[0] < .6 * g[1]: out[cv] = g[2]
        log('   curve %s (%s): meeting zeros here %s, distance %s' % (cv, rows and next(r['zeros'] for r in rows if r['curve'] == cv), ' '.join(sorted(g[2])) if cv in out else 'NOT CLEAR', '%.2g, next %.2g at %s' % (g[0], g[1], np.round(g[3], 3)) if g else '-'))
    return out

def covered(p, h, boxes, l3, dl):
    pass
    B = [(p[i] - h[i], p[i] + h[i]) for i in range(3)]; B[1] = (max(B[1][0], dl[0]), min(B[1][1], dl[1])); near = [q for q in boxes if all(q[i][0] < B[i][1] and q[i][1] > B[i][0] for i in range(3))]
    if not near: return False
    cut = [sorted({B[i][0], B[i][1]} | {v for q in near for v in q[i] if B[i][0] < v < B[i][1]}) for i in range(3)]
    for a in zip(cut[0], cut[0][1:]):
        for d in zip(cut[1], cut[1][1:]):
            if a[0] * d[0] > l3[1] or a[1] * d[1] < l3[0]: continue
            for w in zip(cut[2], cut[2][1:]):
                if not any(q[0][0] <= a[0] and a[1] <= q[0][1] and q[1][0] <= d[0] and d[1] <= q[1][1] and q[2][0] <= w[0] and w[1] <= q[2][1] for q in near): return False
    return True

def value_at(job):
    name, sec, p0, x, p = job; C.LN.set_sc(96); z = UF.follow(S.chart(name if name != 'T2' else 'U', sec, ST).KJ, np.array(p0), np.array([complex(*q) for q in x]), np.array(p))[0]; return None if z is None else [[v.real, v.imag] for v in z]

def same_zero(P, sec, box, G):
    pass
    grp = {l: i for i, g in enumerate(G) for l in g}; L = [(z['label'], z['chart'], [float(v) for v in q[0]], [float(v) for v in q[1]], np.array([complex(*v) for v in z['zero']])) for q in box.values() for z in q[2]]; jobs, idx = [], []
    if not L: return 0, []
    pc, hc = np.array([l[2] for l in L]), np.array([l[3] for l in L]); X = np.array([l[4][2:7] for l in L]); nm = np.max(np.abs(X), axis=1); kind = np.array([l[1] in ('Ls',) for l in L]); lab = np.array([grp[l[0]] for l in L])
    for i, (l, ch, p, h, z) in enumerate(L):
        c = np.where(np.all(np.abs(pc - pc[i]) < (hc + hc[i]) * (1 - 1e-9), axis=1) & (lab > lab[i]) & (kind == kind[i]))[0]
        for k in c:
            if np.max(np.abs(X[k] - X[i])) < .5 * nm[i]:
                m = [float(v) for v in (np.maximum(pc[i] - hc[i], pc[k] - hc[k]) + np.minimum(pc[i] + hc[i], pc[k] + hc[k])) / 2]; jobs += [(L[q][1], sec, L[q][2], [[v.real, v.imag] for v in L[q][4]], m) for q in (i, k)]; idx.append((i, k, m))
    R = P.map(value_at, jobs, chunksize=8) if jobs else []; bad = []
    for n, (i, k, m) in enumerate(idx):
        y, w = R[2 * n], R[2 * n + 1]
        if y is not None and w is not None and np.max(np.abs(np.array([complex(*v) for v in y])[2:7] - np.array([complex(*v) for v in w])[2:7])) < 1e-5 * nm[i]: bad.append((L[i][0], L[k][0], [round(v, 5) for v in m]))
    return len(idx), bad

def child(p, h, k, s):
    p, h = list(p), list(h); h[k] = h[k] / 2; p[k] = p[k] + h[k] if s else p[k] - h[k]; return p, h

def regions(cell, log):
    pass
    b = S.box(cell); (l0, l1), (e0, e1), (v0, v1) = b['lam'], b['dl'], b['vu']; mid = lambda a, c: ((a + c) / 2, (c - a) / 2); kmin = float(l0) ** 3 / float(e1); kmax = float(l1) ** 3 / float(e0) if e0 > 0 else float('inf'); kc = os.environ.get('C5KC')
    PR = pair_rows(b); top = max([float(r['box'][0][1]) for r in PR] or [0]); kc = float(kc) if kc else float('inf') if e0 > 0 else (max(top + .004, kmin) if PR else kmin) if kmin >= 2.8 else 7.3 if b['lam'][1] <= Fr(6, 5) else max(4.0, top + .004); out = []; gr = lambda x, up, D=1024: Fr(math.ceil(x * D) if up else math.floor(x * D), D)
    p, h = zip(mid(l0, l1), mid(e0, e1), mid(v0, v1)); out.append(('K0', list(p), list(h)))
    if kmax > kc * 1.0001:
        s1 = 1 / math.sqrt(kc); s1 = gr(s1 + .0008, True); s0 = Fr(0) if e0 == 0 else gr(1 / math.sqrt(kmax), False); p, h = zip(mid(l0, l1), mid(s0, s1), mid(v0, v1)); out.append(('L', list(p), list(h)))
    if kmin < kc * .9999:
        k0, k1 = gr(kmin, False), gr(min(kmax, kc) + (.02 if kmax > kc else 0), True); f0 = Fr(0) if e0 == 0 else e0; ed = [k0, k1]
        if e0 == 0: ed = [k0] + [Fr(q) for q in ('1', '2', '3', '4', '11/2') if k0 + Fr(1, 4) < Fr(q) < k1 - Fr(1, 4)] + [k1]
        for n, (a, c) in enumerate(zip(ed, ed[1:])):
            r1 = min(e1, Fr(math.ceil(float(l1 ** 3 / a) * 8192) + 1, 8192)) if a > 0 else e1; r0 = max(f0, Fr(max(0, math.floor(float(l0 ** 3 / c) * 8192) - 1), 8192)) if e0 == 0 else f0
            p, h = zip(mid(a, c), mid(r0, r1), mid(v0, v1)); out.append(('U', list(p), list(h)) + (('abcdefg'[n],) if len(ed) > 2 else ()))
    log('cell %s %s sector %d lam %.4f-%.4f dl %.4f-%.4f vu %s-%s kap %.3f-%.3f border %.3f: charts %s' % (cell, b['name'], b['sec'], l0, l1, e0, e1, v0, v1, kmin, kmax, kc, [q[0] + ''.join(q[3:]) for q in out])); return b, out, PR

def main():
    cell, outf = sys.argv[1:3]; np_ = int(sys.argv[3]) if len(sys.argv) > 3 else 6; maxd = int(sys.argv[4]) if len(sys.argv) > 4 else 16; t0 = time.time(); log = lambda *a: print(*a, flush=True); b, reg, PR = regions(cell, log); reg = [q for q in reg if not os.environ.get('C5ONLY') or q[0] + ''.join(q[3:]) in os.environ['C5ONLY'].split(',')]; sec = b['sec']; nodes, op, pair = [], [], []; cost = 0.; twice = 0
    l3 = (b['lam'][0] ** 3, b['lam'][1] ** 3); dl = b['dl']
    PA = pair_rows_A(cell) if 'd' in b else {}
    if PA: log('   pair boxes with an A zero: %s' % ' '.join('%s:%d' % (k, len(v)) for k, v in PA.items()))
    with Pool(np_) as P:
        for fam, p, h, *strip in reg:
            strip = ''.join(strip)
            inside = p
            if fam == 'U':
                k = float(p[0]); d = float(p[1]); m = float(l3[0] + l3[1]) / 2; d = min(max(m / k, float(p[1] - h[1])), float(p[1] + h[1])) if k > 0 else d; k = m / d if d > 0 else k; inside = (min(max(k, float(p[0] - h[0])), float(p[0] + h[0])), d, p[2])
            elif fam == 'L':
                lam, sg = float(p[0]), float(p[1])
                if dl[0] == 0: sg = min(sg, math.sqrt(float(dl[1]) / lam ** 3) * .7)
                inside = (lam, sg, p[2])
            Z = S.zeros_L(cell, inside, log=log) if fam == 'L' else S.zeros(cell, fam, inside, log=log); an = [float(v) for v in inside]
            pl = {}; pa = {k: v for k, v in PA.items() if any(k == z[0] for z in Z)}
            if fam == 'U' and PR:
                q = pl0 = pair_labels(P, sec, an, [(lab, [[v.real, v.imag] for v in z]) for lab, _, z in Z], PR, b, log)
                for r in PR:
                    for lab in q.get(r['curve'], ()): pl.setdefault(lab, []).append(r['box'])
            G = [{lab} for lab, _, _ in Z]
            if fam == 'U' and PR:
                for ab in pl0.values():
                    m = [g for g in G if g & set(ab)]; G = [g for g in G if not g & set(ab)] + [set().union(*m)]
            z0 = {lab: (lab, name, an, [[v.real, v.imag] for v in z]) for lab, name, z in Z}; todo = [(('', '', ''), p, h, [z0[l] for l in sorted(g)]) for g in G]; box = {}
            if any(len(g) > 1 for g in G): log('   common trees: %s' % ' | '.join(' '.join(sorted(g)) for g in G if len(g) > 1))
            for depth in range(maxd + 1):
                if pl or pa:
                    keep = []
                    for bits, p_, h_, zs in todo:
                        c = [(z[0] in pl and covered(p_, h_, pl[z[0]], l3, dl)) or (z[0] in pa and covered_A(fam, p_, h_, pa[z[0]], b)) for z in zs]
                        pair += [dict(fam=fam, path=strip + pname(bits), label=z[0], p=[str(v) for v in p_], h=[str(v) for v in h_]) for z, k in zip(zs, c) if k]; zs = [z for z, k in zip(zs, c) if not k]
                        if zs: keep.append((bits, p_, h_, zs))
                    todo = keep
                    if not todo: break
                R = P.map(one, [(name, sec, lab, a, x, [float(v) for v in p_], [float(v) for v in h_], False) for _, p_, h_, zs in todo for lab, name, a, x in zs], chunksize=1); nxt = []; k = 0
                for bits, p_, h_, zs in todo:
                    r = R[k:k + len(zs)]; k += len(zs); cost += sum(q[4] for q in r)
                    if all(q[0] for q in r): box.setdefault(bits, (p_, h_, []))[2].extend(dict(label=z[0], chart=q[1].get('chart', z[1]), zero=q[2], info=q[1]) for z, q in zip(zs, r)); continue
                    if depth == maxd: op.extend(dict(fam=fam, path=strip + pname(bits), label=z[0], p=[str(v) for v in p_], h=[str(v) for v in h_], why=q[1].get('why', 'partner zero')) for z, q in zip(zs, r)); continue
                    vote = Counter(q[3] for q in r if not q[0]); ax = vote.most_common(1)[0][0]; zn = [(z[0], z[1], [float(v) for v in p_] if q[2] else z[2], q[2] or z[3]) for z, q in zip(zs, r)]
                    for s in (0, 1):
                        q, g = child(p_, h_, ax, s)
                        if fam == 'U' and ((q[0] - g[0]) * max(q[1] - g[1], 0) > l3[1] or (q[0] + g[0]) * (q[1] + g[1]) < l3[0]): continue
                        if fam == 'L' and ((q[1] - g[1]) ** 2 * (q[0] - g[0]) ** 3 > dl[1] or (q[1] + g[1]) ** 2 * (q[0] + g[0]) ** 3 < dl[0]): continue
                        nxt.append((tuple(b_ + str(s) if k_ == ax else b_ for k_, b_ in enumerate(bits)), q, g, zn))
                log('%s%s depth %d: %d of %d zeros hold, %.0f s' % (fam, strip, depth, sum(r[0] for r in R), len(R), time.time() - t0)); todo = nxt
                if not todo: break
            same = same_zero(P, sec, box, G); log('%s%s check by value: %d pairs of pieces of close zeros compared, %d hold the same zero' % (fam, strip, same[0], len(same[1]))); [log('   SAME ZERO %s %s at %s' % q) for q in same[1][:10]]; twice += len(same[1])
            nodes += [dict(fam=fam, path=strip + pname(b_), p=[str(v) for v in q[0]], h=[str(v) for v in q[1]], zeros=q[2]) for b_, q in sorted(box.items())]
    n = sum(len(q['zeros']) for q in nodes); json.dump(dict(cell=cell, name=b['name'], sec=sec, nodes=nodes, open=op, pair=pair), open(outf, 'w')); m = sum(1 for q in nodes for z in q['zeros'] if z['info']['nmult'])
    log('SUMMARY cell %s %s: %d leaves, %d records (%d with multipliers, %d by T2), %d open, %d pieces in pair boxes, %d same zero, search %.0f processor-s, %.0f s' % (cell, b['name'], len(nodes), n, m, sum(1 for q in nodes for z in q['zeros'] if z['chart'] == 'T2'), len(op), len(pair), twice, cost, time.time() - t0)); [log('   OPEN %s %s %s p %s h %s: %s' % (q['fam'], q['path'], q['label'], q['p'], q['h'], q['why'])) for q in op[:12]]

if __name__ == '__main__': main()
