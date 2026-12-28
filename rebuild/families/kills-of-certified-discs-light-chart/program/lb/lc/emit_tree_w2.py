"""emit_tree_w2.py (maker07, 2026-12-24): maker03's emit_tree_q1.py with WINDOWS IN T at any label where the old rules do not hold (CSL1.RefXV1: treeX; use CSL1.killedPX / killedMX (AtRoot), killedPX4 / killedMX4 (AtRoot4)); modules CSLW.<PKG><cell>_<n>; env RW (margin of the windows, 1.06)."""
"""emit_tree_q1.py (maker03, from maker07's emit_tree_v7.py: the model of q itself in the program, ZQK.RefQV1; axis of a cut from the test nearest to closing) OUTDIR REC.jsonl PAIRS.tsv PER (maker07, 2026-12-24): KILLS BY TREES OF HALVINGS WITH THE REFINEMENT BY THE ROWS AND THE MASS TEST WITH KNOWN q on whole-cell certificates (CSL1.RefCV1: treeX).
PAIRS: cell, root, lift (p / m), box number, ..  Data r.. : QX as in emit_cs_v4 (the lists of the tubes), but awr, awi in units 2^-64 (the tree reads them so).  Per pair a tree r.._tp / r.._tm : Tr LW, proved in pieces (r.._tp<k>, kchk r.._p<k> : genB (lfR r.. false) .. ; kjoin r.._p : treeR r.. false r.._tp ;  r.._m : treeR r.. true r.._tm; CSL1.CombV1); r.._h : headR.
Use: CSL1.killedRP5 / killedRM5 (AtRoot), killedRP54 / killedRM54 (AtRoot4).  Float twin with the error rules of the Lean kit (kitm_v2.py, kitrun_v1.py).  Leaf, cheapest first: mass test without sign of q, the whole test without refinement, then for each sign of q: mass test or whole test after no / a short / a long list of operations (0 E, 1 V, 2 U, 3 Y).
Env PC (cost of a piece, 5), PKG (CU), RAT (allowed radius / Lean's radius, 1.06), DMX (depth, 12), MAXL (most leaves, 96), MAXP (tries, 260), ONLY=1 (twin only)."""
import cmath, sys, os, json, math, time, collections, warnings
warnings.filterwarnings('ignore'); A_ = sys.argv[1:]; OUT, REC, PAIRS, PER = A_[0], A_[1], A_[2], int(A_[3]); PKG = os.environ.get('PKG', 'CU'); RAT = float(os.environ.get('RAT', '1.06')); DMX = int(os.environ.get('DMX', '12')); MAXL = int(os.environ.get('MAXL', '96')); MAXP = int(os.environ.get('MAXP', '260')); NMAX = int(os.environ.get('NMAX', '3')); ONLY = os.environ.get('ONLY') == '1'; PC = float(os.environ.get('PC', '6')); sys.argv = ['x', 'none', '/dev/null']
R0 = 'old/maker03/hk/kit'; sys.path[:0] = [R0 + '/heavy', R0 + '/fc/py', R0 + '/fc/ext/kgl']
from emitg import *
from twinq import Lmu, Lb, Lp, FacQ, PR, Rq, steps, FR, KIND, W3, one, lin, TM, N, IX, np
from short_twin import Lw1, Lw2, tmlog, root
import mid_lists_v1 as ML
S64 = float(1 << 64); LQ4 = [(3, 3), (1, 2), (10, -3), (2, -5)]; L5 = lambda W: [(3, 4), (4, -5), (5, -5), (W, -5), (6, 5), (7, 5), (8, 5), (9, 5), (10, 6), (11, 10), (12, 10), (1, 6)]
M6 = [(a, b, c) for a in range(7) for b in range(7 - a) for c in range(7 - a - b)]; I6 = {m: i for i, m in enumerate(M6)}
def hm(ax, sg):
    A = np.zeros((len(M6), len(M6)))
    for m, i in I6.items():
        n = m[ax]
        for j in range(n + 1): k = list(m); k[ax] = j; A[I6[tuple(k)], i] += math.comb(n, j) * (sg * .5) ** (n - j) * .5 ** j
    return A
HM = {(a, s): hm(a, s) for a in range(3) for s in (-1, 1)}; MAPS = [(I6[m], IX[m]) for m in M6 if m in IX]; HI = [I6[m] for m in M6 if m not in IX]; MA = np.array([a for a, _ in MAPS]); MB = np.array([b for _, b in MAPS])
def start(d, Y):
    C = np.zeros((7, len(M6)), complex); r = np.zeros(7)
    for i, (a, b, rr) in enumerate(Y):
        for m, v in dict(a).items(): C[i, I6[tuple(m)]] += int(v) / S64
        for m, v in dict(b).items(): C[i, I6[tuple(m)]] += 1j * int(v) / S64
        r[i] = int(rr) / S64
    rr = np.stack([r + np.abs(C[:, HI].real).sum(1), r + np.abs(C[:, HI].imag).sum(1)], 1); C[:, HI] = 0.      # KGT.shP: the terms of degree 6 are bounded over the whole cell, they do not shrink on a sub-box
    return C, rr, ([int(x) / S64 for x in d['pc']], [int(x) / S64 for x in d['h']])
def tms(C, r):
    o = []
    for i in range(7): c = np.zeros(N, complex); c[MB] = C[i, MA]; q = float(np.abs(C[i, HI].real).sum() + np.abs(C[i, HI].imag).sum()) if HI else 0.; o.append(TM(c, q + r[i] * 1.42))
    return o
wrap = lambda x: (x + math.pi) % (2 * math.pi) - math.pi
def wide(p): a = p[1]; lim = max(abs(math.sin(a)), 1.57 - math.cos(a) if math.cos(a) < 0 else 0.); return lim / max(p[2], 1e-9)
def nreal(p):
    s = abs(math.sin(p[1])); lo, hi = 0., .999
    for _ in range(40): m = (lo + hi) / 2; lo, hi = (m, hi) if m < s * (1 - m * m / 2) else (lo, m)
    return lo / max(p[2], 1e-9)
def phase(F, L, extra=None):
    w = [0] * F.n; c = np.zeros(N, complex); r = ar = 0.
    for i, m in L: w[i] += m
    for i in range(F.n):
        if w[i]:
            if F.L[i] is None: return None
            c += w[i] * F.L[i].c; r += abs(w[i]) * F.L[i].r; ar += w[i] * math.atan2(F.c[i].imag, F.c[i].real)
    if extra: m, ly, cy = extra; c += m * ly.c; r += abs(m) * ly.r; ar += m * math.atan2(cy.imag, cy.real)
    return (0., ar, float(np.abs(c.imag).sum()) + r), c
def ways(F, L, ly, cy):
    em = F.prod(Lmu)[1]; ex = F.prod(L)[1]; o = []
    for md, j in ((0, 1), (1, 3)):
        if ex and (em == 0 or j * ex % em): continue
        k = -j * ex // em if ex else 0; p = phase(F, [(i, j * m) for i, m in L] + [(i, k * m) for i, m in Lmu])
        if p: o.append((md, k) + p)
        break
    if ex % 2 == 0 and ex and ly is not None:
        p = phase(F, L, (ex // 2, ly, cy))
        if p: o.append((2, 0) + p)
    return o
def choose1(F, g, s0, s1):
    ly = tmlog(g); cy = g.c[0]
    if up_lean(F, LQ4) > math.log(512.) - .05: return None, 0., None
    best = dict(rp=0, rm=0, mp=0, mm=0, mg=0, ep=0, em=0, eg=0, k3=1, k5=1); ra = rb = 0.; pa = pb = None
    for md, k, p, c in ways(F, Lb(13), ly, cy):
        x = wide(p)
        if x > ra or pa is None: ra = x; pa = c; best.update(rp=0, mp=md, ep=k)
    for md, k, p, c in ways(F, Lb(14), ly, cy):
        x = wide((p[0], p[1] + math.pi, p[2]))
        if x > rb or pb is None: rb = x; pb = c; best.update(rm=0, mm=md, em=k)
    if s1 < 1:
        z = up_lean(F, [(i, -m) for i, m in Lb(14)]); need = math.log(1.02 * 1458 / (s0 ** 12 * (1 - s1 ** 4) ** 3))
        if z < 90 and -z - .02 > need and rb < 3: rb = 9.; best.update(rm=1, mm=0, em=0, k3=int(math.exp(min(-z - .01, 60.))))
        if ra < 3:
            z = up_lean(F, L5(13)); need = math.log(1.02 * 1944 / (s0 ** 8 * (1 - s1 ** 4) ** 5))
            if z < 90 and -z - .02 > need:
                for md, k, p, c in ways(F, Lp(13), ly, cy):
                    x = nreal(p)
                    if x > ra: ra = x; pa = c; best.update(rp=1, mp=0, ep=0, mg=md, eg=k, k5=int(math.exp(min(-z - .01, 60.))))
    return best, min(ra, rb), (pa if ra <= rb else pb)
NOT = dict(rp=0, rm=0, mp=0, mm=0, mg=0, ep=0, em=0, eg=0, k3=1, k5=1)
from tm_v2 import Bad
PYD = 'old/maker03/hk/kit/q1/'
choose_ = choose
def choose(sl, l1, l2):
    """emitg.choose with the check that the sizes really lie below 1 / (3 k1) and 1 / (27 k2) (maker07 then: for a second size above 1 / 27 there is no threshold, choose gave k2 = 1 all the same and the kernel refused)"""
    t = choose_(sl, l1, l2); return t if t and l1 + .02 < -math.log(3 * t[0][3]) and l2 + .02 < -math.log(27 * t[0][4]) else None
exec(open(PYD + 'kitm_v5.py').read()); _kr = open(PYD + 'kitrun_v1.py').read(); assert _kr.count('if not q < .999') == 1; exec(_kr.replace('if not q < .999', 'if not q < %s' % os.environ.get('QLIM', '.72')))      # maker11 then: near 1 the remainder of the logarithm is too steep
def firstq(s, Y, q=None):
    """Leaf.first with the model of q as first power (ZQK.boxTQ, boxMQ)"""
    QS = math.sqrt(Y[1].mag()) * 1.0001; R = RK(QS, Y[1])
    if q is not None: R.PW[1] = q
    fr = FR[s.kind]; regs = [(0, s.r2), (0, s.r3), (0, s.s), (0, Y[0]), (1, kone(1.))] + [(fr[i], Y[i + 2]) for i in range(5)] + [(0, s.A2[0]), (0, s.A2[1]), (0, kone(W3)), (0, kone(W3.conjugate())), (0, kone(float(s.sg)))]
    n0, n1, O = s.P['n0'], s.P['n1'], s.P['outs']; ksteps(R, s.P['steps'][n0:n0 + n1], regs); return QS, R, regs, FK([regs[O[0]], regs[O[2]]], QS)
Leaf.first = firstq
exec(open('old/maker07/l1/py/win_v%s.py' % os.environ.get('WINV', '4')).read()); RW = float(os.environ.get('RW', '1.06'))

def choose2(F, gl, s0, s1):
    """kchoose1 with the two sides of label 1 apart: (par, ratio 1+, ratio 1-, polynomials)"""
    best = dict(rp=0, rm=0, mp=0, mm=0, mg=0, ep=0, em=0, eg=0, k3=1, k5=1); ra = rb = 0.; pa = pb = None
    for md, k, a, e, c in kways(F, Lb(13), gl):
        x = pwide(a, e)
        if x > ra or pa is None: ra = x; pa = c; best.update(rp=0, mp=md, ep=k)
    for md, k, a, e, c in kways(F, Lb(14), gl):
        x = pwide(a + math.pi, e)
        if x > rb or pb is None: rb = x; pb = c; best.update(rm=0, mm=md, em=k)
    if s1 < 1:
        z = F.size([(i, -m) for i, m in Lb(14)]); need = math.log(1.02 * 1458 / (s0 ** 12 * (1 - s1 ** 4) ** 3))
        if z < 90 and -z - .02 > need and rb < 1.3: rb = 9.; best.update(rm=1, mm=0, em=0, k3=int(math.exp(min((need - z) / 2, 60.))) + 2)
        if ra < 1.3:
            z = F.size(L5(13)); need = math.log(1.02 * 1944 / (s0 ** 8 * (1 - s1 ** 4) ** 5))
            if z < 90 and -z - .02 > need:
                for md, k, a, e, c in kways(F, Lp(13), gl):
                    x = pnreal(a, e)
                    if x > ra: ra = x; pa = c; best.update(rp=1, mp=0, ep=0, mg=md, eg=k, k5=int(math.exp(min((need - z) / 2, 60.))) + 2)
    return best, ra, rb, pa, pb
def rnd(t): n = int(t * S64); k = max(0, n.bit_length() - 26); return (n >> k) << k
def fullw(lf, st, g, q1):
    """(par, thr, ratio, polynomial, six lists of break points): old rules where they hold, else windows in T; ratio 9 where windows are used (their margin is RW)"""
    QS, R, regs, F1 = st; n0, n1, O = lf.P['n0'], lf.P['n1'], lf.P['outs']; regs = list(regs); ksteps(R, lf.P['steps'][n0 + n1:], regs); F = FK([regs[j] for j in O], QS); no = (None, None, 0., None, None)
    if not F.ok:                                        # a factor has no logarithm on the box: cut the axis along which it varies most
        w_ = [(float(np.abs(regs[j][1].c[1:]).sum()) / max(abs(regs[j][1].c[0]), 1e-300), j) for i, j in enumerate(O) if not F.l[i]]; return None, None, .01, 1j * np.abs(regs[max(w_)[1]][1].c), None
    if F.size(LQ4) > math.log(512.) - .02: return no
    gl = klog(g); b, ra, rb, pa, pb = choose2(F, gl, lf.s0, lf.s1); W = [[] for _ in range(6)]; ql = klog(q1) if q1 is not None else (cmath.sqrt(gl[0]), KM(gl[1].c / 2, gl[1].er / 2, gl[1].ei / 2), 2) if gl else None; low = 9.      # third entry: only even powers
    def win(j):
        w, o = winlab(F, lf, ql, j, RW)
        if w is None: return False
        W[j] = ([0] if o.gz else []) + [rnd(t) for t in w[1:]]; return True
    for j, x, p in ((0, ra, pa), (1, rb, pb)):
        if x >= RAT: low = min(low, x)
        elif win(j): b.update(dict(rp=0, mp=0, ep=0, mg=0, eg=0) if j == 0 else dict(rm=0, mm=0, em=0))
        else: return None, None, min(x, RAT * .99), p, None
    S = {j: (F.size(Lw1(*WLAB[j])), F.size(Lw2(*WLAB[j]))) for j in range(2, 6)}; ok = [j for j in S if choose(lf.sl64, *S[j])]; ch = None
    while ok:
        ch = choose(lf.sl64, max(S[j][0] for j in ok), max(S[j][1] for j in ok))
        if ch: break
        ok.remove(max(ok, key=lambda j: max(S[j])))
    for j in range(2, 6):
        if j not in ok and not win(j): return None, None, .5, F.prod([(i, -m) for i, m in Lw2(*WLAB[j])])[1], None
    return b, (ch[0] if ok else thr(lf.sl64, -20.)[0]), low, None, W
GAX = os.environ.get('GAX', '1') == '1'
OPS = [(2, 3), (5,), (5, 5)]      # 5 = the five rows solved together (CSL1.solve5)
if os.environ.get('OPSX'): OPS += [tuple(int(c) for c in w) for w in os.environ['OPSX'].split(',')]      # maker03: more lists, e.g. OPSX=012355,0123012355
def sroot(g):
    """(mode, model of the root) for q^2 = g: 1 = root of g, 2 = root of -g, None = neither has a real part away from 0"""
    v = float(np.abs(g.c[1:]).sum()) + g.r
    if v > .85 * abs(g.c[0]): return None
    b = None
    for md, x in ((1, g), (2, -g)):
        z0 = np.sqrt(x.c[0] + 0j); z0 = z0 if z0.real >= 0 else -z0
        try: q, dq = root(x, 2, z0)
        except Exception: continue
        lo = q.c[0].real / max(float(np.abs(q.c[1:].real).sum()) + 1e-300, 1e-300)
        if lo > 1.3 and dq < .05 * abs(q.c[0]) and (b is None or lo > b[0]): b = (lo, md, q)
    return b and b[1:]
def leaf(kind, sg, C, r, box, lift):
    """((sp, root polynomial, [data per sign]), None) or (None, polynomial that decides the axis)"""
    Y = kms(C, r); g = Y[1]
    if lift < 0: Y[4], Y[5], Y[6] = -Y[4], -Y[5], -Y[6]
    F = Leaf(kind, sg, box); st = F.first(Y); QS = int(st[0] * S64) + 1; mt = list(thr(F.sl64, -20.)[0])
    def dat(md, par, th, ops, mu, x): return dict(QS=QS, md=md, par=par, thr=list(th), ops=ops, mu=mu, ratio=min(x, 9.))
    m = F.mass(st, None, g); ax = m[2] if m else None
    if m and m[1] >= RAT: return dict(sp=0, q=None, s=[dat(1, NOT, mt, (), 0, m[1]) if m[0] == 0 else dat(0, NOT, mt, (), 2, m[1])]), None
    b, th, x, c, W = fullw(F, st, g, None); ax = c if c is not None else ax
    if x >= RAT: return dict(sp=0, q=None, s=[dict(dat(0, b, th, (), 0, x), w=W)]), None
    try: R = Ref(kind, sg, Y, F.r2, F.r3, F.s) if kind in ('C', 'D2') else None
    except Bad: R = None
    rt = sroot(TM(g.c, math.hypot(g.er, g.ei))); Q3 = None
    if rt:
        try: m0 = kroot(g if rt[0] == 1 else -g, rt[1].c); m0 = m0 if rt[0] == 1 else m0.mI(); m = m0 * g; Q3 = (m, -m); Q1 = (m0, -m0)
        except Bad: pass
    if Q3 is None: rt, Q3 = None, (q3ball(g, st[0]),)
    o = []
    for iq, q3 in enumerate(Q3):
        w = None; bb = (0., ax); q1 = Q1[iq] if rt else None
        try: stq = F.first(Y, q1) if rt else st
        except Bad: stq = None
        for ops in ((),) + (tuple(OPS) if R else ()):
            if ops:
                Yr = R.dif(ops, q3)
                try: s2 = F.first(Yr, q1)
                except Bad: continue
            else:
                Yr, s2 = Y, stq
                if s2 is None: continue
            if rt:
                m = F.mass(s2, q3, g)
                if m and m[0] == 1 and m[1] >= RAT: w = dat(0, NOT, mt, ops, 1, m[1]); break
                if m and m[2] is not None and m[1] > bb[0] and bb[0] != .9: bb = (m[1], m[2])
            if ops or rt:
                try: b, th, x, c, W = fullw(F, s2, g, q1)
                except Bad: continue
                if c is not None and (x > bb[0] or x == .01): bb = (.9 if x == .01 else x, c)
                if x >= RAT: w = dict(dat(0, b, th, ops, 0, x), w=W); break
        if w is None: return None, (bb[1] if rt or not GAX else 1j * np.abs(g.c))      # no root of q^2 on the box: cut the axis along which q^2 varies most (GAX=0: old way)
        o.append(w)
    return dict(sp=rt[0] if rt else 0, q=rt[1].c if rt else None, s=o), None
def axis_of(c, C):
    w = [0., 0., 0.]
    if c is not None:
        for m, i in IX.items():
            n = sum(m)
            if n:
                for a in range(3):
                    if m[a]: w[a] += abs(c[i].imag) * m[a] / n
        if max(w) > 1e-6: return int(np.argmax(w))
    w = [0., 0., 0.]
    for i in range(1, 7):
        for a in range(3): m = [0, 0, 0]; m[a] = 1; w[a] += abs(C[i, I6[tuple(m)]]) / max(abs(C[i, 0]), 1e-2)
    return int(np.argmax(w))
def grow(kind, sg, C, r, box, l):
    st = collections.Counter()
    def go(C, box, k):
        st['tried'] += 1
        if st['open'] or st['tried'] > MAXP or st['leaves'] >= MAXL: st['open'] += 1; return None
        try: o, c = leaf(kind, sg, C, r, box, l)
        except Exception as ex: o, c = None, None; st[type(ex).__name__] += 1
        if o: st['leaves'] += 1; st['least'] = min([st['least'] or 9.] + [x['ratio'] for x in o['s']]); return o
        if k >= DMX: st['open'] += 1; return None
        ax = axis_of(c, C); q = []
        for sg_ in (-1, 1): c2, h2 = list(box[0]), list(box[1]); h2[ax] /= 2; c2[ax] += sg_ * h2[ax]; q.append(go(C @ HM[ax, sg_].T, (c2, h2), k + 1))
        return [ax] + q
    t = go(C, box, 0); return t, st
def par(b, t): return '⟨%d, %d, %d, %d, %d, %d, %d, %d, %d, %s, %s, %s⟩' % (t[3], t[4], b['k3'], b['k5'], b['rp'], b['rm'], b['mp'], b['mm'], b['mg'], z_(b['ep']), z_(b['em']), z_(b['eg']))
S128 = 1 << 128
def dq(c, im): return 'unp 160 mon6 %s' % pack([(m, int(round((c[i].imag if im else c[i].real) * S128))) for m, i in IX.items() if sum(m) <= 5], 160)
def sgt(x): return '⟨⟨⟨%d, %s, %s, %d, %d, %d⟩, [%s], %d⟩, %s⟩' % (x['QS'], 'true' if x['md'] else 'false', par(x['par'], x['thr']), x['thr'][0], x['thr'][1], x['thr'][2], ', '.join(map(str, x['ops'])), x['mu'], '[]' if not any(x.get('w') or []) else '[' + ', '.join('[' + ', '.join(map(str, l)) + ']' for l in x['w']) + ']')
def tree(t):
    if isinstance(t, dict): return '.lf ⟨%d, %s, %s, %s, %s⟩' % (t['sp'], dq(t['q'], 0) if t['sp'] else '[]', dq(t['q'], 1) if t['sp'] else '[]', sgt(t['s'][0]), sgt(t['s'][1]) if len(t['s']) > 1 else 'nS')
    return '.nd %d (%s) (%s)' % (t[0], tree(t[1]), tree(t[2]))
def cost(t): return sum((.45 if x['md'] or x['mu'] else 1.) + sum(2.2 if o == 5 else .35 for o in x['ops']) for x in t['s']) if isinstance(t, dict) else cost(t[1]) + cost(t[2])
def pieces(t, r, l, b):
    """text lines, term of the tree, term of the proof"""
    B, k = [], [0]
    def go(t, s):
        if isinstance(t, dict) or cost(t) <= PC:
            n = k[0]; k[0] += 1; B.append('def %s_t%s%d : Tr LW := %s' % (r, l, n, tree(t))); B.append('kchk %s_%s%d : genB (lfX %s %s) %s_t%s%d %s' % (r, l, n, r, b, r, l, n, s)); return '%s_t%s%d' % (r, l, n), '%s_%s%d' % (r, l, n)
        a, p = go(t[1], '(S3.L %s %d)' % (s, t[0])); c, q = go(t[2], '(S3.R %s %d)' % (s, t[0])); return '(.nd %d %s %s)' % (t[0], a, c), '(nd_ok %s %s)' % (p, q)
    a, p = go(t, 'S3.root'); return B + ['def %s_t%s : Tr LW := %s' % (r, l, a), 'kjoin %s_%s : treeX %s %s %s_t%s := treeX_of (t := %s_t%s) %s_h (show genB (lfX %s %s) %s_t%s S3.root = true from %s)' % (r, l, r, b, r, l, r, l, r, r, b, r, l, p)]
rec = []; seen = {}
for l in open(REC):
    d = json.loads(l)
    if 'pc' in d: d['box_no'] = seen[d['root']] = seen.get(d['root'], -1) + 1; rec.append(d)
cell = rec[0]['cell']; many = {r for r, b in seen.items() if b}; t0 = time.time()
def nam(d): return 'r%d' % (1000 * (d['box_no'] + 1) + d['root'] if d['root'] in many else d['root'])
want = {(int(x[1]), x[2], int(x[3]) if len(x) > 3 and x[3].isdigit() else 0) for x in (l.rstrip('\n').split('\t') for l in open(PAIRS)) if x[0] == cell}
rec = sorted([d for d in rec if any((d['root'], l, d['box_no']) in want for l in 'pm')], key=lambda d: (d['root'], d['box_no'])); os.makedirs(OUT + '/CSLW', exist_ok=True); LEFT, keep, H, CO = [], [], collections.Counter(), [0.]
for d0 in rec:
    w = [(d0['root'], l, d0['box_no']) in want for l in 'pm']; d, Y = ML.lists(d0); d['box_no'] = d0['box_no']; C, r, box = start(d, Y); T = [None, None]
    for j, l in enumerate((1, -1)):
        if not w[j]: continue
        t, st = grow(d['kind'], d['sg'], C, r, box, l)
        if st['open']: LEFT.append((cell, d['root'], 'pm'[j], d['box_no'], d0['kind'], 'open leaves, tried %d closed %d' % (st['tried'], st['leaves'])))
        else: T[j] = (t, st['leaves'], st['least']); H[st['leaves']] += 1; CO[0] += cost(t)
    if any(T): keep.append((d, Y, T, w, d0['kind']))
if not ONLY:
    G, cur, k = [], [], 0
    for x in keep:                                   # at most PER leaves a module (a pair with more stands alone)
        n = sum(cost(t[0]) for t in x[2] if t)
        if cur and k + n > PER: G.append(cur); cur, k = [], 0
        cur.append(x); k += n
    if cur: G.append(cur)
    for n, grp in enumerate(G):
        nm = '%s%s_%d' % (PKG, cell, n); B, info, aw = [], [], {}
        for d, Y, T, w, kd0 in grp:
            r = nam(d); o, o2 = runY(d, Y, 1), runY(d, Y, -1); D, wr, wi = data(d, Y, o, o2); wr, wi = [[(m, (v + (1 << 63)) >> 64) for m, v in w_] for w_ in (wr, wi)]; D['kb'] = D['kp'] = '0'; a = (d['pc'][2], d['h'][2])
            if a not in aw: i = aw[a] = len(aw); B += ['def awr%d : Dig := unp 160 mon6 %s' % (i, pack(wr, 160)), 'def awi%d : Dig := unp 160 mon6 %s' % (i, pack(wi, 160)), '']
            D['awr'], D['awi'] = 'awr%d' % aw[a], 'awi%d' % aw[a]; B += ['/-- root %d, box %d, kind %s, sign %+d -/' % (d['root'], d['box_no'], kd0, d['sg']), 'def %s : QX where' % r] + ['  %s := %s' % kv for kv in D.items()] + ['', 'kchk %s_h : headR %s' % (r, r), '']
            for l, b, t in (('p', 'false', T[0]), ('m', 'true', T[1])):
                if t: B += pieces(t[0], r, l, b)
            B.append(''); info.append(dict(cell=cell, root=d['root'], box=d['box_no'], name=r, kind=kd0, sg=d['sg'], p=bool(T[0]), m=bool(T[1]), want=w, ratio=[round(t[2], 2) if t else 0 for t in T], leaves=[t[1] if t else 0 for t in T], cost=[round(cost(t[0]), 1) if t else 0 for t in T]))
        X = ['import CSL1.RefXV1', 'import R0SC.BoxQ2', 'import CSL1.KthV1', '', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '', '/-! # CSLW.%s (hk/kit/q1/emit_tree_q1.py, maker03, 2026-12-24): kills by trees of halvings of whole-cell certificates with the refinement by the rows, all rules at label 1, cell %s, %s.  Digits = the lists of the tubes. -/' % (nm, cell, ', '.join(nam(c[0]) for c in grp)), '', 'namespace CSLW.%s' % nm, 'open CSL1 ZQK R0SC.Box MixTM5 KGT KGS', '', 'def nS : SW := ⟨⟨⟨0, false, ⟨0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩, 0, 0, 0⟩, [], 0⟩, []⟩', '']
        open('%s/CSLW/%s.lean' % (OUT, nm), 'w').write('\n'.join(X + B + ['end CSLW.%s' % nm, ''])); json.dump(info, open('%s/CSLW/%s.json' % (OUT, nm), 'w'))
    print(cell, 'modules', len(G), end=' ')
open('%s/%s.left.tsv' % (OUT, cell), 'w').write(''.join('\t'.join(map(str, x)) + '\n' for x in LEFT))
print(cell, 'pairs wanted', len(want), 'closed', sum(H.values()), 'left', len(LEFT), 'leaves', sum(k * v for k, v in H.items()), 'by number of leaves', dict(sorted(H.items())), 'cost %.0f' % CO[0], 'secs %.0f' % (time.time() - t0), flush=True)
