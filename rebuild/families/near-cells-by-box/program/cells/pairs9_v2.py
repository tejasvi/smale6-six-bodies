import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(3):
    ROOT_ = os_.path.dirname(ROOT_)
import sys, os, json, glob
from fractions import Fraction as Fr
H = ROOT_ + '/program/cells/'
sys.path.insert(0, H)
sys.path += [H + 'ext_kt4f', H + 'ext_kt4f/pylib']
import npamh_emit_b2u_v2 as B
import pkl_rec_v1 as PR
E5, EM, EB2, SC = (B.E5, B.EM, B.EB2, B.SC)
KEYS9 = B.KEYS9
if len(KEYS9) == 9:
    KEYS9.append('PNeP_B2X')

def setup(w0, w1, q0, q1, t0, t1):
    E5.set_cross()
    E5.set_canon()
    E5.set_rect2()
    E5.set_u4()
    E5.set_crossL()
    E5.set_ysign()
    LN = 2 ** 20
    g = {}
    E5._TC[0] = [LN] * 6
    E5._TC[1] = [int(Fr(LN) / (E5.E3.zbound(Fr(0), w1, e1) * E5.E3.zbound(q0, q1, e2) * E5.E3.zbound(t0, t1, 0))) for e1, e2 in E5.EXQ6]
    E5._TC2[0] = [LN] * 6
    E5._TC2[1] = [int(Fr(LN) / (E5.E3.zbound(w0, w1, -e1) * E5.E3.zbound(q0, q1, -e2) * E5.E3.zbound(t0, t1, 0))) for e1, e2 in E5.EXQ6]
    g['KAP'] = 2 * SC * w1.denominator ** 12 // w1.numerator ** 12
    g['ln56'] = LN
    g['ld56'] = int(Fr(LN) / (w1 ** 20 * q1 ** 8))
    w16, w06 = (w1 ** 6, w0 ** 6)
    g['hn1'], g['hd1'], g['hn0'], g['hd0'] = (w16.numerator, w16.denominator, w06.denominator, w06.numerator)
    return g

def plo(a, b):
    return min(a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])

def phi(a, b):
    return max(a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])

def rat_table(g, a, b):
    one, up, dn = ((1, 1, 1, 1), (g['hd0'], g['hn0'], g['hn1'], g['hd1']), (g['hd1'], g['hn1'], g['hn0'], g['hd0']))
    if a == 7:
        return [(6,) + one, (5,) + one] if b in (1, 2, 3) else [(5,) + dn] if b in (0, 4) else []
    if a == 8:
        return [(5,) + one] if b in (0, 4) else [(5,) + up] if b in (1, 2, 3) else []
    return []

def rat_ok(RA, RB, t):
    c, a0, b0, a1, b1 = t
    yr, yi, zr, zi = (RA[c][:2], RA[c][2:], RB[4][:2], RB[4][2:])

    def sep(p0, p1, q0, q1):
        return p1 * b0 < SC * a0 * q0 and p1 * b1 < SC * a1 * q0 or (SC * a0 * q1 < p0 * b0 and SC * a1 * q1 < p0 * b1)
    return sep(plo(yr, zr) - phi(yi, zi), phi(yr, zr) - plo(yi, zi), RB[c][0], RB[c][1]) or sep(plo(yr, zi) + plo(yi, zr), phi(yr, zi) + phi(yi, zr), RB[c][2], RB[c][3])

def check_pair(g, ra, rb, a, b):
    a, b = (7 if a == 9 else a, 7 if b == 9 else b)
    if a > b:
        ra, rb, a, b = (rb, ra, b, a)
    m = check_pair0(g, ra, rb, a, b)
    if m is None and os.environ.get('PAIRS_RATIO') != '0' and (any((rat_ok(ra, rb, t) for t in rat_table(g, a, b))) or any((rat_ok(rb, ra, t) for t in rat_table(g, b, a)))):
        return 'ratio'
    return m

def check_pair0(g, ra, rb, a, b):
    pP, pF = (lambda k: k in (5, 7), lambda k: k in (6, 8))
    if a < 5 and b < 5:
        return E5.pairMv(ra, rb, a, b, g['KAP'])
    if a == b:
        sg4 = a in (5, 6)
        c1 = any((EM.sepC(ra, rb, c, False) for c in range(7)))
        c2 = any((EM.sepC(ra, rb, c, sg4 and c == 4) for c in range(7)))
        return 'rect_b2' if c1 and c2 else None
    if {a, b} in ({5, 7}, {6, 8}):
        return 'rect_57' if any((EM.sepC(ra, rb, c, False) for c in (0, 1, 5, 6))) else None
    if pP(a) and pF(b) or (pF(a) and pP(b)):
        rP, rF = (ra, rb) if pP(a) else (rb, ra)
        if EM.magok(rP, rF, 6, 6, False, g['ln56'], g['ld56']):
            return 'magPF_s6'
        return 'crossPF_s5' if E5.crossR(rP, rF, 5, 5) else None
    rb2, rpl, kb2, kpl = (ra, rb, a, b) if a >= 5 else (rb, ra, b, a)
    one = (1, 1)
    hn, hd = (one if kpl in (2, 3) else (g['hn1'], g['hd1'])) if pP(kb2) else one if kpl in (0, 1, 4) else (g['hn0'], g['hd0'])
    if kb2 in (5, 6):
        return 'prod4' if EB2.prod4_ok(rb2, rpl, hn, hd) else None
    return 'prod4U' if B.prod4U_ok(rb2, rpl, hn, hd) else None

def good(d):
    return bool(str(d.get('result', '')).startswith('whole') and d.get('kill') not in (None, 'fails', 'exc') and d.get('nz_ok'))

def load(root):
    L = {}
    for f in glob.glob(root + '/wbc/wbc_*.jsonl'):
        for ln in open(f):
            d = json.loads(ln)
            L.setdefault((d['key'].split('_')[0], d['cls']), {})[d['key']] = d
    C, miss = ({}, [])
    for (bk, idx), c in sorted(L.items()):
        for k, d in c.items():
            if good(d):
                f = '%s/wbc/cert/%s_%s_%s.json' % (root, k, idx, 'W0' if d['result'] == 'whole_8585' else 'W1')
                DC = PR.cert_record(json.load(open(f)))[0]
                C.setdefault((bk, idx), []).append((KEYS9.index(k), PR.rects(DC), d))
        if (bk, idx) not in C:
            miss.append((bk, idx, {k: (v.get('result'), v.get('kill')) for k, v in c.items()}))
    return (C, miss)
if __name__ == '__main__':
    root = sys.argv[1]
    box = [Fr(x) for x in sys.argv[2:8]]
    g = setup(*box)
    C, miss = load(root)
    for c in C:
        C[c].sort(key=lambda x: (x[2]['kill'] != 'whole', 0 if x[0] < 5 else 1 if x[0] in (7, 8) else 2))
    wall = [c for c in C if c[0] == 'PNeP' and c[1] in (22, 23, 28, 29, 38, 39) or (c[0] == 'PNf' and 48 <= c[1] <= 53)]
    base = [c for c in C if c not in wall]
    ck = lambda a, b: check_pair(g, a[1], b[1], a[0], b[0]) if a[0] <= b[0] else check_pair(g, b[1], a[1], b[0], a[0])
    bad = [(a, b) for i, a in enumerate(base) for b in base[i + 1:] if ck(C[a][0], C[b][0]) is None]
    cand, nf = ({}, {})
    for c in wall:
        nf[c] = [(KEYS9[x[0]], [b for b in base if ck(x, C[b][0]) is None]) for x in C[c]]
        cand[c] = [x for x, (k, f) in zip(C[c], nf[c]) if not f] or [C[c][min(range(len(C[c])), key=lambda i: len(nf[c][i][1]))]]
    best = [None, 10 ** 9]

    def go(i, ch, n):
        if n >= best[1]:
            return
        if i == len(wall):
            best[0], best[1] = (dict(ch), n)
            return
        for x in cand[wall[i]]:
            k = sum((ck(x, ch[w]) is None for w in wall[:i]))
            ch[wall[i]] = x
            go(i + 1, ch, n + k)
            del ch[wall[i]]
            if best[1] == 0:
                return
    go(0, {}, 0)
    ch = best[0]
    fail = bad + [(c, KEYS9[ch[c][0]], b) for c in wall for b in base if ck(ch[c], C[b][0]) is None] + [(a, KEYS9[ch[a][0]], b, KEYS9[ch[b][0]]) for i, a in enumerate(wall) for b in wall[i + 1:] if ck(ch[a], ch[b]) is None]
    print(os.path.basename(root), 'classes', len(C), 'without', miss, 'charts', {c[0] + str(c[1]): KEYS9[ch[c][0]] for c in wall}, 'kills on parts', {c[0] + str(c[1]): d['kill'] for c in C for d in [(ch[c] if c in ch else C[c][0])[2]] if d['kill'] != 'whole'}, 'FAIL', len(fail), fail[:12], 'fails per chart', {c[0] + str(c[1]): [(k, len(f)) for k, f in nf[c]] for c in wall}, flush=True)
    json.dump({'fail': str(fail), 'miss': miss, 'charts': {'%s_%d' % c: KEYS9[(ch[c] if c in ch else C[c][0])[0]] for c in C}}, open(root + '/choice9.json', 'w'))
