import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(3):
    ROOT_ = os_.path.dirname(ROOT_)
import sys, os, json, pickle, itertools, time
import numpy as np
from fractions import Fraction as Fr
H = ROOT_ + '/program/cells/'
sys.path.insert(0, H)
sys.path += [H + 'ext_kt4f', H + 'ext_kt4f/pylib']
os.environ.setdefault('NPNP_KT4', H + 'ext_kt4f')
import pairs9_v2 as P9
import maw_emit_v1 as ME
import seeds120_v1 as SD
sys.path.append(H + 'ext_pair')
import pairkit_v1 as PK
KEYS9, SC = (P9.KEYS9, P9.SC)
WALLC = [('PNeP', i) for i in (22, 23, 28, 29, 38, 39)] + [('PNf', i) for i in range(48, 54)]

def chart_of(a, r, x):
    w, q, t = x
    W, Q = (w ** 6, q ** 6)
    e = (t ** 3 - 1j) / (t ** 3 + 1j)
    u2, u3, X, Y, c12, c13, c23 = r
    if a == 1:
        return np.array([u2 / W, u3, X, Y / W, c12 / W, c13 / W, c23 / W ** 2])
    if a == 0:
        f = Q ** 4 * W ** 7 / e ** 2
        return np.array([u2 / W, u3, 1 / (X * f), 1 / (Y * f), c12 / W, c13, c23 * f / W])
    if a in (2, 7, 9):
        z = np.array([u2 / W, u3, (X / u2 - 1) / W ** 2, Y / u3, c12, c13, c23 / W])
    elif a == 3:
        z = np.array([u2 / W, u3, (-X / u2 - 1) / W ** 2, Y / u3, c12, c13, c23 / W])
    elif a in (4, 8):
        z = np.array([u2 / W, u3, X / u2, Y / u3, c12 / W, c13, c23 * q ** 8 * w ** 8 / e])
    else:
        return None
    return z if a < 5 else SD.to_u('PNf' if a == 8 else 'PNeP', z)
PARTNER = {('PNb', 76): ('PNeP', 29), ('PNb', 77): ('PNeP', 28), ('PNb', 80): ('PNeP', 22), ('PNb', 81): ('PNeP', 23)}
PARTNER.update({b: a for a, b in list(PARTNER.items())})
DEGS = [(3, 1, 5, 3), (5, 3, 6, 5), (6, 3, 8, 4), (8, 3, 10, 6)]
DEGS = {'old': [(3, 1, 5, 3), (5, 3, 6, 5), (8, 5, 8, 5), (8, 5, 10, 6)], 'two': DEGS[:2]}.get(os.environ.get('PLAN_DEGS'), DEGS)

def flip(a, z):
    return z if a in (7, 8, 9) else np.concatenate([z[:4], -z[4:]])

def dist(A, C):
    a, c = (np.concatenate([A[2:4], A[4:]]), np.concatenate([C[2:4], C[4:]]))
    m = np.sqrt((1 + np.abs(a) ** 2) * (1 + np.abs(c) ** 2))
    f = np.array([1, 1, -1, -1, -1])
    return min(np.max(np.abs(a - c) / m), np.max(np.abs(a - f * c) / m))
KER, KIL = ({}, {})

def single(a, z0, box, root, name, S):
    PR, SF, SA, WC = (ME.PR, ME.SF, ME.SA, ME.WC)
    lo, hi = ([], [])
    for part in P9.B.box3_of(KEYS9[a], *box).split(','):
        u, v = part.split(':')
        lo.append(Fr(u))
        hi.append(Fr(v))
    p0 = [float((u + v) / 2) for u, v in zip(lo, hi)]
    Hh = [float((v - u) / 2) for u, v in zip(lo, hi)]
    tr = []
    for cfg in ((8, 5, 8, 5), (8, 5, 10, 6)):
        if (a, cfg) not in KER:
            f = '%s/rows_kind%d.json' % (root, a)
            json.dump({'n': 7, 'rows': S[a][0]}, open(f, 'w'))
            os.environ['NPAMC_ROWS'] = f
            KER[a, cfg] = PK.F.Kernel(H + 'ext_pk2/rows_npamc_v1.py', *cfg)
        K = KER[a, cfg]
        try:
            x0, r0 = K.zero(p0, z0)
            R = K.cell(p0, Hh, x0, certout=True)
        except Exception as ex:
            tr.append((a, cfg[2], str(ex)[:60]))
            continue
        if not np.max(np.abs(x0 - z0)) < 0.02 * (1 + np.max(np.abs(z0))):
            tr.append((a, cfg[2], 'start moved'))
            continue
        tr.append((a, cfg[2], int(R['rc']), float('%.3g' % min(R.get('worst') or 9000000000.0, 9000000000.0))))
        if R['rc'] != 0 or 'cert' not in R:
            continue
        DC = PR.cert_record(R['cert'])[0]
        ks = dict(zip(S[a][4], S[a][5]))
        if a not in KIL:
            KIL[a] = SF.Kills(ks)
        r = SF.best(DC, KIL[a])
        nz = []
        if r is None or r[2] > 8:
            q = SA.tree_any(DC, KIL[a])
            r = ('any:' + ','.join(q[3]), q[0], q[1], q[2]) if q is not None and (r is None or q[1] < r[2]) else r
        for e in S[a][1:4]:
            E = WC.KO.tup(e)
            dv, c = WC.killval(DC, ('mul', E, ('conj', E)), WC.envX4W)
            nz.append(c > 0 and dv < 0.998 * c)
        if r is None or not all(nz):
            tr[-1] += ('no exclusion' if r is None else 'nz',)
            continue
        f = '%s/wbc/cert/X%s_%s_%d.json' % (root, KEYS9[a], name, cfg[2])
        json.dump(R['cert'], open(f, 'w'))
        return ((a, PR.rects(DC), {'result': 'whole', 'kill': 'whole' if r[2] == 1 else 'parts_%d' % r[2], 'kill_name': r[0], 'nz_ok': True, 'file': f}), tr)
    return (None, tr)

def main():
    root = sys.argv[1]
    box = [Fr(x) for x in sys.argv[2:8]]
    t0 = time.time()
    g = P9.setup(*box)
    S = ME.specs()
    C, miss = P9.load(root)
    sd = json.load(open(root + '/seeds120.json'))
    x = sd['point']
    Z = {(k, int(i)): np.array([complex(float(a), float(b)) for a, b in v]) for k, d in sd['zeros'].items() for i, v in d.items()}
    V = {c: SD.common(c[0], c[1], v, x) for c, v in Z.items()}
    assert len(Z) == 120 and sd['complete']
    for c in C:
        C[c].sort(key=lambda y: (y[2]['kill'] != 'whole', 0 if y[0] < 5 else 1 if y[0] in (7, 8) else 2))
        C[c] = [y for y in C[c] if y[0] in S]
    need = sorted([(m[0], m[1]) for m in miss] + [c for c in C if not C[c]])
    C = {c: v for c, v in C.items() if v}
    prs, info = ([], [])
    other = {}
    for c in list(need):
        sz = sorted(((float(np.max(np.abs(chart_of(a, V[c], x)))), a) for a in (1, 2, 3, 4, 7)))
        other['%s_%d' % c] = [[round(m, 2) for m, _ in sz[:3]]]
        for m, a in sz[:3]:
            y, tr = single(a, chart_of(a, V[c], x), box, root, '%s_%d' % c, S)
            other['%s_%d' % c] += tr
            if y:
                C[c] = [y]
                need.remove(c)
                break
    todo = list(need)
    while todo:
        o = sorted(((dist(V[c], V[d]), c, d) for i, c in enumerate(todo) for d in todo[i + 1:])) if len(todo) > 1 else []
        kn = [(c, PARTNER[c]) for c in todo if c in PARTNER and PARTNER[c] in todo]
        if os.environ.get('PLAN_PARTNER') == '0':
            kn = []
        if kn:
            c, d = kn[0]
        elif todo[0] in PARTNER and os.environ.get('PLAN_PARTNER') != '0':
            c = todo[0]
            d = PARTNER[c]
        elif o and o[0][0] < 0.5:
            _, c, d = o[0]
        else:
            c = todo[0]
            d = min(((dist(V[c], V[d]), d) for d in Z if d != c))[1]
        q = sorted((dist(V[c], V[e]) for e in Z if e not in (c, d)))
        prs.append((c, d, dist(V[c], V[d]), q[0]))
        todo = [y for y in todo if y not in (c, d)]
    seen = {}
    cl = [y for p in prs for y in p[:2]]
    bad = [y for y in set(cl) if cl.count(y) > 1]
    pairs = []
    kits = {}
    left = []
    for n, (c, d, d1, d2) in enumerate(prs):
        r = dict(cls=[c, d], dist=round(float(d1), 5), next=round(float(d2), 5), tries=[])
        info.append(r)
        if c in bad or d in bad:
            r['why'] = 'three classes together'
            left += [y for y in (c, d) if y not in C]
            continue
        cand = sorted(((float(max(np.max(np.abs(chart_of(a, V[c], x))), np.max(np.abs(chart_of(a, V[d], x))))), a) for a in (1, 2, 3, 4, 7)))
        ok = False
        for degs, (m, a) in [(dg, y) for dg in DEGS for y in cand]:
            if (a, degs) not in kits:
                kits[a, degs] = PK.Kit(S[a][0], dict(zip(S[a][4], S[a][5])), root + '/kit', degs)
            K = kits[a, degs]
            e = 2 if a == 4 else 6
            w0, w1, q0, q1, tt0, tt1 = box
            p0, Hh = PK.box_grid([w0 ** e, q0 ** e, tt0], [w1 ** e, q1 ** e, tt1])
            try:
                zc, zd = (chart_of(a, V[c], x), chart_of(a, V[d], x))
                zd = min((zd, flip(a, zd)), key=lambda u: np.max(np.abs(u - zc)))
                CC, i1 = K.cert(p0, Hh, K.start(zc, zd))
                R = K.records(CC) if CC is not None and (not i1.get('zero')) else None
            except Exception as ex:
                i1 = {'exc': str(ex)[:120]}
                CC = R = None
            r['tries'].append(dict(a=a, degs=degs, size=round(m, 2), rc=i1.get('rc'), worst=i1.get('worst'), dmin=i1.get('dmin'), zero=i1.get('zero'), exc=i1.get('exc'), parts=None if R is None else [R['mem'][s]['parts'] for s in (1, -1)], deg=None if R is None else R['DG']))
            if R is None:
                continue
            m1 = np.array([complex(R['mem'][1]['DC']['cR'][j], R['mem'][1]['DC']['cI'][j]) / SC for j in range(7)])
            near = lambda u: min(np.max(np.abs(u - m1)), np.max(np.abs(flip(a, u) - m1)))
            sc = 1 if near(zc) <= near(zd) else -1
            k = len(pairs)
            pairs.append(dict(a=a, C=CC, R=R, cls=(c, d)))
            for y, s in ((c, sc), (d, -sc)):
                C[y] = [(a, R['mem'][s]['rect'], {'result': 'pair', 'kill': 'whole' if R['mem'][s]['parts'] == 1 else 'parts_%d' % R['mem'][s]['parts'], 'pair': k, 's': s})]
            ok = True
            break
        if not ok:
            left += [y for y in (c, d) if y not in C]
    ck = lambda a, b: P9.check_pair(g, a[1], b[1], a[0], b[0]) if a[0] <= b[0] else P9.check_pair(g, b[1], a[1], b[0], a[0])
    wall = [c for c in C if len(C[c]) > 1]
    base = [c for c in C if len(C[c]) == 1]
    nf = {c: [[b for b in base if ck(y, C[b][0]) is None] for y in C[c]] for c in wall}
    fail = [(a, b) for i, a in enumerate(base) for b in base[i + 1:] if ck(C[a][0], C[b][0]) is None]
    cand = {c: [y for y, f in zip(C[c], nf[c]) if not f] or [C[c][min(range(len(C[c])), key=lambda i: len(nf[c][i]))]] for c in wall}
    best = [None, 10 ** 9]

    def go(i, ch, n):
        if n >= best[1]:
            return
        if i == len(wall):
            best[0], best[1] = (dict(ch), n)
            return
        for y in cand[wall[i]]:
            k = sum((ck(y, ch[w]) is None for w in wall[:i]))
            ch[wall[i]] = y
            go(i + 1, ch, n + k)
            del ch[wall[i]]
            if best[1] == 0:
                return
    go(0, {}, 0)
    ch = {c: best[0][c] if c in best[0] else C[c][0] for c in C}
    L = sorted(ch)
    fail = [(a, KEYS9[ch[a][0]], b, KEYS9[ch[b][0]]) for i, a in enumerate(L) for b in L[i + 1:] if ck(ch[a], ch[b]) is None]
    plan = dict(other=other, root=os.path.basename(root), box=[str(v) for v in box], classes=len(ch), left=left, fail=fail, pairs=info, charts={'%s_%d' % c: KEYS9[ch[c][0]] + (' pair%d' % ch[c][2]['pair'] if 'pair' in ch[c][2] else '') for c in L if c in WALLC or 'pair' in ch[c][2] or KEYS9[ch[c][0]].split('_')[0] != c[0] or (ch[c][0] > 4)}, parts={'%s_%d' % c: ch[c][2]['kill'] for c in L if ch[c][2]['kill'] != 'whole'}, ok=len(ch) == 120 and (not left) and (not fail), secs=round(time.time() - t0))
    json.dump(plan, open(root + '/plan.json', 'w'), default=str)
    pickle.dump(dict(plan=plan, entries=[(c, ch[c][0], ch[c][2]) for c in L], pairs=pairs), open(root + '/plan.pkl', 'wb'))
    short = [(r['cls'], r['dist'], r['next'], r.get('why'), [(t['a'], t['degs'][2], t['rc'], t['worst'] and float('%.3g' % t['worst']), t['zero'], t['parts']) for t in r['tries'][-3:]]) for r in info]
    print('PLAN', plan['root'], 'OK' if plan['ok'] else 'OPEN', 'classes', len(ch), 'left', left, 'fail', len(fail), fail[:4], 'other charts', [k for k in other if tuple([k.split('_')[0], int(k.split('_')[1])]) in ch and 'pair' not in ch[k.split('_')[0], int(k.split('_')[1])][2]], 'pairs', short, 'parts', len(plan['parts']), 'secs', plan['secs'])
if __name__ == '__main__':
    main()
