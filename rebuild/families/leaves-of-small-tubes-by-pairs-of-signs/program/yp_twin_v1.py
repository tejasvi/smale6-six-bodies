#!/usr/bin/env python3
"""yp_twin_v1.py: exact twin and data of KZK.MixV1.coreY (BDY): per position pairing  None (excluded) | free (T1 for the 64 orbits, no matrix) | mix (one matrix, 64 representatives T1 / H / T3); no energy test when nothing is mix.
packY(Dm, rot) -> ('ok', B, info) | ('fail', reason, info);  Dm = models: dict(rho, u) (tube front baseDM) or dict(a, u) (KZK.baseA)."""
import sys, os, math, cmath
sys.dont_write_bytecode = True; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.set_int_max_str_digits(0)
import dz_twin_v1 as Dz
T, H, M, Q2, S = Dz.T, Dz.H, Dz.M, Dz.Q2, Dz.S
qmul, qadd, qsub, qcst, qwid, qsup, cok, cx, dy, k0, qnz = Dz.qmul, Dz.qadd, Dz.qsub, Dz.qcst, Dz.qwid, Dz.qsup, Dz.cok, Dz.cx, Dz.dy, Dz.k0, Dz.qnz
def _orbs():
    done = set(); L = []
    for i in range(256):
        if i in done: continue
        a, b = i % 16, i // 16; done.update(x + 16 * w for x, w in ((a, b), (b, 15 - a), (15 - a, 15 - b), (15 - b, a))); L.append((a, b))
    return L
ORB = _orbs()   # = KZK.orbL
def t1(pr, a, b):
    if not (pr.nz(a) or pr.nz(b)): return None, -9., None
    q = pr.q(a, b)
    if not cok(q): return None, -9., None
    cq = k0(q); d = qsub(q, qcst(cq)); m = max(abs(cq[1]) / (T.jIm(d) + 1), -cq[0] / (T.jRe(d) + 1)); return (cq if T.t1Ex(q, cq) else None), m, cq
class Pq:
    """the T1 part of H.Pr with its own roots: y[k] = seed (qrsq) or ('disc', e, r): any root of 1 / Z_k lies in |y| <= r / 2^64 because |Z_k| > e / 2^64 and e r^2 >= 2^192"""
    def __init__(s, Q, Zq, y, wide=True):
        s.Q = Q; s.y = []; s.yd = []; s.oky = True
        for k in range(4):
            v = Dz.qrsq(Zq[k], y[k])
            if cok(v): s.y.append(v); s.yd.append(('seed', y[k])); continue
            e = Q2.low(Zq[k]) if wide else -1
            if e <= 0: s.oky = False; s.y.append(v); s.yd.append(None); continue
            r = math.isqrt((1 << 192) // e) + 2; s.y.append(qwid(qcst((0, 0)), r)); s.yd.append(('disc', e, r))
        s.w = {}; s.iw = {}; s.iv = {}; s.qc = {}; s.z = {}
    psq = H.Pr.psq; q = H.Pr.q; nz = H.Pr.nz
FMAX = float(os.environ.get('FMAX', '50'))
def rho(p1):
    """spectral radius of the bounds |1 - C A| (power iteration): the weighted contraction of resR needs only this below 1"""
    t = [[qsup(v) / S for v in q] for q in p1.T]; x = [1.0] * 5; r = 0.
    for _ in range(30):
        y = [sum(a * b for a, b in zip(q, x)) + 1e-12 for q in t]; r = max(a / b for a, b in zip(y, x)); m = max(y); x = [max(v / m, 1e-9) for v in y]
    return r
def packY(Dm, rot, its=(2, 3)):
    Q, P6, E = H.front(Dm, 10 + rot); info = dict(n={}, worst={}, frames={}); bad = [k for k, v in Q.items() if not cok(v)] + [i for i, v in enumerate(P6) if not cok(v)]
    if bad: return 'fail', 'base ' + ' '.join(map(str, bad))[:60], info
    try: r0, r = H.rdat6(Q['R'], Q['iR'], Q['R02'], Q['R03']); r1, s = H.rdat6(Q['R'], Q['iR'], Q['R12'], Q['R13'])
    except (H.Fail, Q2.Fail, T.Fail) as ex: return 'fail', 'roots ' + str(ex)[:60], info
    if not (r[0] and s[0]): return 'fail', 'roots', info
    cnt = lambda k, m: (info['n'].__setitem__(k, info['n'].get(k, 0) + 1), info['worst'].__setitem__(k, min(info['worst'].get(k, 9e9), m)))
    B = dict(r0=r0, r1=r1, ce=(0, 0), cE=(0, 0), cD=(0, 0), Eh=0, Dh=0, en=False); kinds = ''
    for k, (z0, z1, o0, o1) in enumerate(T.ORI(r, s)):
        nm = 'p%d%d' % (k >> 1, k & 1); B[nm] = None
        if qnz(qsub(qmul(qsub(z0, z1), qmul(Q['R'], qsub(o0, o1))), qmul(Q['r01'], Q['S'])), 0): continue
        x0, x1 = qmul(Q['R'], o0), qmul(Q['R'], o1); Zq = T.ZHq(Q, z0, z1)
        if min(abs(cx(x)) for x in Zq) < 1e-12: return 'fail', 'centre', info
        y = [dy(1 / cmath.sqrt(cx(x))) for x in Zq]; pr = Pq(Q, Zq, y)
        if not pr.oky: return 'fail', 'y', info
        L = []; op = []
        for j, (a, b) in enumerate(ORB):
            c = [(False, a, b), (True, b, 15 - a)]; c.sort(key=lambda w: abs(cx(pr.psq(w[1]))) - abs(cx(pr.psq(w[2])))); got = None; mm = -9.
            for fl, a_, b_ in c:
                cq, m, _ = t1(pr, a_, b_); mm = max(mm, m)
                if cq is not None: got = (fl, a_, b_, cq); cnt('T', m); break
            L.append(got)
            if got is None: op.append((j, c, mm))
        if not op: B[nm] = dict(kind='free', y=y, yd=pr.yd, l=[(g[0], g[3]) for g in L]); kinds += 'T'; continue
        if any(v[0] == 'disc' for v in pr.yd): info['m1'] = min(o[2] for o in op); info['open'] = len(op); return 'fail', 'wideT1', info
        if not B['en']:
            cE = k0(E); d = qsub(E, qcst(cE)); G = qsub(E, T.S0q(Q)); cD = k0(G)
            if not (cok(d) and 2 * abs(cE[1]) + 3 * qsup(d) < cE[0]): return 'fail', 'rotations', info
            B.update(ce=cE, cE=cE, cD=cD, Eh=cE[0] + T.jRe(d), Dh=max(0, cD[0] + T.jRe(qsub(G, qcst(cD)))), en=True)
        cand = []
        for fr in ('plain', 'mirror'):
            for big in (0, 1):
                p = dict(big=big, y=y); p1 = (M.PrM if fr == 'mirror' else H.Pr)(Q, P6, z0, z1, x0, x1, p); f, C = M.factor(p1)
                if f is not None and f < FMAX and rho(p1) < .97: cand.append((f, fr, big, p1, p, C))
        info['open'] = len(op)
        if not cand: info['m1'] = min(o[2] for o in op); return 'fail', 'matrix', info
        cand.sort(key=lambda w: w[0]); why = ''; done = False
        for f, fr, big, p1, p, C in cand[:2]:
            p1.mat(C, 0); p.update(C=C, nc=0, ts=[[qsup(v) for v in q] for q in p1.T], mir=(fr == 'mirror')); R = [None if g is None else (g[1], g[2], 0, 0, [0] * 5, dict(T.T0, cq=g[3])) for g in L]; ok = True; loc = []
            for j, c, mm in op:
                got = None; w = None
                for fl, a_, b_ in c:
                    w = M.code_searchX(p1, B['Eh'], B['Dh'], a_, b_, its)
                    if w[0] is not None: got = (a_, b_, w[0], w[1], w[2], w[3]); break
                if got is None: why = 'code ' + str(w[5])[:150]; ok = False; break
                R[j] = got; loc.append(('TH3'[got[2]], w[4]))
            if ok: B[nm] = dict(kind='mix', big=big, y=y, C=C, ts=p['ts'], mir=(fr == 'mirror'), l=R); info['frames'][nm] = '%s %d %.2g' % (fr, big, f); [cnt(*x) for x in loc]; done = True; break
        if not done: info['m1'] = op[0][2]; return 'fail', why, info
        kinds += 'M'
    if not kinds: return 'fail', 'no pairing', info
    info['kind'] = kinds; return 'ok', B, info
# ---- number 71 or HOLD on the three rotations of the energy, from models (twin of KZC.leaf71 to come) ----
P20 = 1 << 20
def numK(ep, y0, tN, sm, sp): return y0 > 0 and sm > 0 and sp > 0 and 27 * tN ** 10 * 2 ** 40 <= 262144 * (y0 * sm) ** 6 and (P20 + tN) * ep ** 3 * sp ** 3 < 2 ** 80 * (sp + tN) ** 3
def k71(Dm, rot=0):
    """('ok', data, margin) | ('fail', which rotation, margin): on every rotation Re E <= S (HOLD) or number 71 with linear bounds (cert71_of): E.re 2^20 <= ep S, y0 S <= sg E.im 2^20, sm <= 2^20 S <= sp  (M = 1)"""
    Q, P6, E = H.front(Dm, 10); s = T.S0q(Q)
    if not (cok(E) and cok(s)): return 'fail', 'base', -9.
    cs = k0(s)[0]; ds = T.jRe(qsub(s, qcst(k0(s)))); slo, shi = cs - ds, cs + ds
    if slo <= 0: return 'fail', 'S', -9.
    sm = slo * P20 // S; sp = -(-shi * P20 // S); dat = []; mg = 9.; X = E
    for k in range(3):
        if k: X = qmul(H.OM, X)
        c = k0(X); d = qsub(X, qcst(c)); jr, ji = T.jRe(d), T.jIm(d); eh = c[0] + jr
        if eh <= slo: dat.append(('hold',)); mg = min(mg, 1 - eh / slo); continue
        ep = -(-eh * P20 // slo); y0 = (abs(c[1]) - ji) * P20 // shi; sg = 1 if c[1] > 0 else -1
        if y0 <= 0: return 'fail', 'rot %d y' % k, -1.
        t = int((262144. * (float(y0) * sm) ** 6 / 27 / 2 ** 40) ** .1)
        while t > 0 and 27 * t ** 10 * 2 ** 40 > 262144 * (y0 * sm) ** 6: t -= 1
        e_ = ep / P20; m = ((1 + t / sp) / (1 + t / P20) ** (1 / 3)) - e_; mg = min(mg, m)
        if not numK(ep, y0, t, sm, sp): return 'fail', 'rot %d %.4f' % (k, m), mg
        dat.append(('k71', ep, y0, sg, t))
    return 'ok', dict(sm=sm, sp=sp, rot=dat), mg
# ---- Lean text ----
n = lambda x: '(%d)' % x if x < 0 else '%d' % x
zs = lambda p: '(%s, %s)' % (n(int(p[0])), n(int(p[1]))); v5 = lambda l, f=str: '⟨' + ', '.join(f(x) for x in l) + '⟩'; m5 = lambda Mx, f=str: v5(Mx, lambda r: v5(r, f)); N5 = '⟨0, 0, 0, 0, 0⟩'; Z5 = m5([[(0, 0)] * 5] * 5, zs); bo = lambda b: 'true' if b else 'false'
rdL = lambda d: '⟨%s, %s, %d, %d, %d⟩' % (zs(d['z1']), zs(d['z2']), d['De'], d['r1'], d['r2']); rdS = lambda d: '⟨%d, %d, %s⟩' % (d['m'], d['k'], rdL(d['d']))
def tdH(kd, t):
    if kd == 0: return 'KZK.txq ' + zs(t['cq'])
    if kd == 1: return 'tdv0'
    return '⟨false, %s, %d, %d, %d, %d, %s, %s, %s, %s, %d, %d, %d, solm0, fun _ => (0, 0), 0, 0, fun _ => 0, %s⟩' % (zs(t['cq']), t['lo'], t['hi'], t['RL'], t['RH'], bo(t['md']), zs(t['e']), zs(t['ra']), zs(t['rk']), t['KP'], t['TS'], t['TR'], bo(t['nd']))
def data(B):
    o = ''; nm = []
    for q in ('p00', 'p01', 'p10', 'p11'):
        p = B[q]
        if p is None: nm.append('KZK.PY.non'); continue
        if p['kind'] == 'free': o += 'noncomputable def F%s : KZK.PY := .free ⟨false, %s, KZK.zc5, %s, %s⟩\n  [%s]\n' % (q, ', '.join(zs(y) for y in p['y']), N5, N5, ', '.join('(%s, %s)' % (bo(f), zs(c)) for f, c in p['l']))
        else: o += 'noncomputable def F%s : KZK.PY := .mix %s ⟨%s, %s, %s, %s, %s⟩\n  %s\n  [%s]\n' % (q, bo(p['mir']), bo(p['big']), ', '.join(zs(y) for y in p['y']), m5(p['C'], zs), N5, N5, m5(p['ts']), ',\n   '.join('⟨%d, %d, %d, %d, %s, %s⟩' % (r[0], r[1], r[2], r[3], v5(r[4]), tdH(r[2], r[5])) for r in p['l']))
        nm.append('F' + q)
    return o + 'noncomputable def B : KZK.BDY := ⟨⟨%s, %s, none, none, none, none, %s, %s, %s, %d, %d⟩, %s⟩\n' % (rdS(B['r0']), rdS(B['r1']), zs(B['ce']), zs(B['cE']), zs(B['cD']), B['Eh'], B['Dh'], ', '.join(nm))
OPEN = 'open LBHCNK LBHCNK.HT2 LBHCNK.Q2 R3A3E1B.T3A LBHCNT C13EDS DegK2.T3Mix\n'
ls = lambda l: '[' + ', '.join(str(int(x)) for x in l) + ']'
def tube_leaf(name, cn, c, B, a, b, rot, head=''):
    """leaf module on a piece of a tube certificate cn.cert (c = the piece)"""
    t3 = lambda v: '(%d, %d, %d)' % tuple(v)
    return 'import KZK.TxqV1\nimport %s\n\nset_option autoImplicit false\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\n/-! # %s (yp_twin_v1.py): a leaf of the light heavy pack KZK.leafYM.  %s  Standard axioms only. -/\n\nnamespace %s\n%s\nnoncomputable def P : Pc := ⟨%s⟩\n%s\ntheorem leaf : KOnR T3M %s.cert %s %s := KZK.leafYM %d P B (by decide +kernel)\nend %s\n\n#print axioms %s.leaf\n' % (cn, name, head, name, OPEN, ', '.join(ls(c[k]) for k in ('xA', 'xB', 'uPolys', 'rd')), data(B), cn, t3(a), t3(b), rot, name, name)
