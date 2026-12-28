import sys, os, math, time; sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0); sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
from fractions import Fraction as Q
import ea_side_v1 as E, ea_half_v1 as EH, ea_piece_v1 as P, ea_ceb_v1 as C, ea_coll_v1 as EC, ea_leaf_v1 as LF, ea_oth_v1 as OTH, ea_oth_v2 as OT2, ea_nonown_v1 as NO, ea_hom_v4 as H, numpy as np
from ea_side_v1 import ONE, KR, IR, XT, z
import ea_fast_v1
HP = [('K', 'hK'), ('Hk', 'hH'), ('An', 'hA'), ('Y1', 'hY'), ('mu5', 'h5'), ('Om', 'hO'), ('m5', 'h6')]
FI = 'tH th tau m L5 Om M1 M2 M3 mu5 a2 be x3 ie ip A2 A3 N21 N32 Y1 s V5 v2 v3 c2 g W1 W2 W3 H w5'.split(); LI = 'YL HL w5L x3L OmU rho'.split(); up = lambda x: EH.rel(x, True); dn = lambda x: EH.rel(x, False)
def okc(N, L):

    th, tH, tau = N['th'], N['tH'], N['tau']; W, q = 1 + th ** 2, 1 - th ** 4; Md = N['M1'] + N['M2'] * N['a2'] ** 3 + N['M3'] * N['be'] ** 3; Mx = N['M1'] + N['M2'] * N['a2'] + N['M3'] * N['be']; Ky = N['mu5'] * N['Y1'] + tau * (N['M1'] * (N['Y1'] + 1) + N['M2'] * (N['Y1'] + N['ie']) + N['M3'] * (N['Y1'] + N['ip']))
    KB = 12 * Ky * N['g'] + 24 * (N['mu5'] * (N['s'] * N['V5'] + tH * (N['c2'] / 2)) + tau ** 3 * (N['M1'] * (N['c2'] / 2) + N['M2'] * (N['s'] * (tH * N['v2']) + N['c2'] / 2) + N['M3'] * (N['s'] * (tH * N['v3']) + N['c2'] / 2))) + 4 * tau ** 3 * (N['M1'] * N['W1'] + N['M2'] * N['W2'] + N['M3'] * N['W3'])
    X1 = tH * (2 * th ** 4 + 3 * th ** 2 + 1) + th ** 4 + 3 * th ** 2 + 2; L3 = q ** 2 * (q ** 2 * (28 * N['m']) - tH * KB) - tH * (4 * W ** 2 * (tau ** 3 * Md * X1)); K2 = 12 * N['mu5'] * W ** 5 * (Md * (th ** 5 + 1)); Kb = (th ** 4 + 1) * (W ** 3 * N['mu5'] * N['Y1'] + tH * Ky) * N['x3'] * (N['w5'] * N['H']) / (q * N['Om'] ** 2)
    Ke = N['mu5'] + N['N21'] * N['A2'] + N['N32'] * N['A3']; K10 = 12 * W ** 4 * (tH * W * Mx * Ke + (N['M2'] * N['a2'] * N['A2'] + N['M3'] * N['be'] * N['A3']) * (tH * th ** 2 + 1)); K00 = 12 * W ** 4 * (Ky * Mx); hQ = q ** 2 * N['L5'] * L['YL'] - tH * Ky; KL = q * hQ * L['x3L'] * (L['w5L'] * L['HL']) / (W ** 2 * L['OmU'] ** 2); r = L['rho']
    for nm, c in (('tH', 0 < tH), ('th', 0 <= th < 1), ('thc', tH <= th ** 3), ('tauc', tH <= tau ** 2), ('L5', 0 < N['L5']), ('Om', 0 < N['Om']), ('hB', tH * KB <= q ** 2 * (28 * N['m'])), ('rho', 0 < r), ('hQ', 0 <= hQ), ('hK', 0 <= KL), ('fin', tau ** 3 * K2 / r + Kb * K10 / r ** 2 + Kb * K00 / r ** 3 < L3), ('fin1', tau ** 9 * (W * tH ** 2 * r ** 4 + tH * N['mu5'] * W ** 3 * r ** 3) < KL ** 3)):
        if not c: return nm
    return None
def cone(TT):

    A, ef, ee = TT.envs(); pr = H.prg(TT.cls); nm = {n: i for i, n in pr.names.items()}
    try: fl = E.frun(A, pr.ins, ef)
    except AssertionError as e: return None, str(e)[:44]
    U = {n: fl[nm[n]].mag() for n in H.UP}; Lf, ph = {}, {}
    for n in H.LO:
        v, ph[n] = EH.best(fl[nm[n]])
        if v <= 0: return None, 'low %s %.2g' % (n, v / max(abs(fl[nm[n]].c0()), 1e-300))
        Lf[n] = v
    w, ab = C.window(H.numbers(U, Lf, (TT.box[4] + TT.box[5]) / ONE), False)
    if w is None: return None, ab
    if w < .02: return None, 'window %.2f' % w
    g, (A_, B_) = H.unit(TT.cls, fl); pr = H.prg(TT.cls, A_, B_); fl = E.frun(A, pr.ins, ef); r, D = E.exact(pr.ins, ee, fl, TT.TS)
    if r is None: return None, 'exact inverse %s' % D
    R = [int(XT.gmagN(IR, r[nm[n]])) for n in H.UP]; u = {n: Q(x, ONE) for n, x in zip(H.UP, R)}; Hh = {n: EH.hp(KR, IR, r[nm[n]], fl[nm[n]].c0(), EH.cint(ph[n])) for n, _ in HP}; k = {n: EH.klow(Hh[n]) for n in Hh}
    if min(k.values()) <= 0: return None, 'exact half-plane %s unit 2^%d' % (min(k, key=k.get), g)
    tH = Q(TT.box[4] + TT.box[5], ONE); D0 = up(u['d']); kK, kH, k6 = k['K'], k['Hk'], k['m5']
    N = dict(tH=tH, th=E.th_of(tH), tau=Q(math.isqrt((tH.numerator << 80) // tH.denominator) + 1, 1 << 40), Om=k['Om'], L5=dn(k['mu5'] / D0), s=up(u['Om'] * u['K'] * D0 ** 2 / kH), V5=up(u['V5k'] / (D0 * kK)), v2=up(u['v2k'] / (D0 * kK)), v3=up(u['v3k'] / (D0 * kK)), c2=up(u['c2n'] / kH), g=up(u['X3'] * D0 / (k6 * kK * kH ** 2)), H=up(u['Hk'] / (kK * D0 ** 2)), w5=up(D0 ** 2 / k6), m=dn(12 * k['An'] / (28 * u['K'] * u['Hk'] ** 2 * u['m5'] * D0)), N21=up(u['M2P1'] / D0), N32=up(u['M3P2'] / D0))
    N.update({n: up(u[n] / D0) for n in ('M1', 'M2', 'M3', 'mu5', 'Y1')}); N.update({n: up(u[n]) for n in ('a2', 'be', 'x3', 'ie', 'ip', 'A2', 'A3', 'W1', 'W2', 'W3')}); L = dict(YL=dn(k['Y1'] / D0), HL=dn(kH / (D0 ** 2 * u['K'])), w5L=dn(D0 ** 2 / u['m5']), x3L=dn(1 / N['be'] ** 2), OmU=up(u['Om']), rho=EH.rel(Q(10. ** ((ab[0] + ab[1]) / 2)), True, 20)); w = okc(N, L)
    if w: return None, 'exact %s unit 2^%d' % (w, g)
    return dict(kind='C', d=D, N=N, L=L, R=R, H=Hh, kK=kK, kH=kH, kA=k['An'], kY=k['Y1'], k5=k['mu5'], k6=k6, D0=D0, A=A_, B=B_, win=ab[1] - ab[0]), None
def weights(TT, why):

    A, ef, _ = TT.envs(); pr = H.prg(TT.cls); nm = {n: i for i, n in pr.names.items()}
    try: fl = E.frun(A, pr.ins, ef)
    except AssertionError: return C.weights(TT, why)
    w = np.zeros(3); f = why.split(); ns = [f[1]] if f[0] == 'low' else ['Hk', 'An', 'mu5', 'Y1']
    for n in ns: g = fl[nm[n]]; c = np.abs(g.c[0]); w += np.array([sum(c[k] for k, m in enumerate(A.mon) if m[i]) for i in range(3)]) / max(1e-300, abs(g.c0()))
    return list(w)
def phase(TT, sd):

    c = TT.__dict__.get('_F')
    if c is None or c['id'] != (tuple(TT.box), id(TT.cen)): c = TT._F = dict(id=(tuple(TT.box), id(TT.cen)))
    pr = H.prg(TT.cls); nm = {n: i for i, n in pr.names.items()}; ins = pr.ins[:pr.n1]
    if 'fl' not in c:
        A, ef, ee = TT.envs()
        try: c['fl'] = E.frun(A, ins, ef)
        except AssertionError as e: c['fl'] = None
        c['ee'] = ee
    fl = c['fl']
    if fl is None: return None
    a, b = nm['h3m'], nm['N5t']; assert (a, b) == (67, 85); m, ph = EH.best2(fl[a], fl[b] if sd else -fl[b])
    if m <= 1e-9: return None
    if 'r' not in c: c['r'], c['D'] = E.exact(ins, c['ee'], fl, TT.TS)
    r, D = c['r'], c['D']
    if r is None: return None
    ci = EH.cint(ph); q, p = (EH.hp(KR, IR, r[i], fl[i].c0(), ci) for i in (a, b)); lo = lambda h: Q(h[2], 1 << h[3]) - Q(h[4], ONE); hi = lambda h: Q(h[2], 1 << h[3]) + Q(h[4], ONE)
    return dict(kind='F', d=D, q=q, p=p, win=float(m)) if lo(q) > 0 and (hi(p) < 0 if sd else lo(p) > 0) else None
DEEP = int(os.environ.get('DEEP', '7'))
class Stop(Exception): pass
def tree(T0, sd, pcs, maxp, st):

    def go(box):
        st['tests'] += 1; key = tuple(box); Pc = T0 if list(box) == list(T0.box) else P.sub(T0, box); d = phase(Pc, sd)
        if d is not None: pcs.append((Pc, d, sd)); return ('leaf', len(pcs) - 1)
        if key in st['cone']: return ('leaf', st['cone'][key])
        d, w = cone(Pc) if key not in st['bad'] else (None, st['bad'][key])
        if d is not None:
            if 'W' not in st:
                st['W'], st['Wm'] = OTH.oth(T0); st['WR'], st['WRm'] = (None, 0.) if st['W'] else OT2.oth_re(T0)
            if st['W'] is None and st['WR'] is None:
                o, m = (None, (0, 0)) if Pc is T0 else OTH.oth(Pc)
                if o is not None: d['oth'] = o
                else:
                    o, m2 = (None, st['WRm']) if Pc is T0 else OT2.oth_re(Pc)
                    if o is None: d, w = None, 'OTHER %.2f %.4f' % (min(m), m2)
                    else: d['othR'] = o
        if d is not None: pcs.append((Pc, d, None)); st['cone'][key] = len(pcs) - 1; return ('leaf', len(pcs) - 1)
        st['bad'][key] = w; st['why'] = w; st['at'] = ' '.join('%.6f+-%.6f' % (box[2 * i] / ONE, box[2 * i + 1] / ONE) for i in range(3))
        if len(pcs) + 1 >= maxp or st['tests'] > 3 * maxp or min(box[2 * i + 1] / T0.box[2 * i + 1] for i in (0, 1)) < 2 ** -DEEP: raise Stop
        ww = OTH.weights(Pc) if w.startswith('OTHER') else weights(Pc, w); ax = max(range(3), key=lambda i: ww[i] if box[2 * i + 1] % 2 == 0 else -1); c, h = box[2 * ax], box[2 * ax + 1]; r = h // 2; o = []
        for s in (-1, 1): b = list(box); b[2 * ax], b[2 * ax + 1] = c + s * r, r; o.append((c + s * r, r, go(b)))
        return ('uCt'[ax], (o[0][0], r), (o[1][0], r), o[0][2], o[1][2])
    return go(list(T0.box))
qq = lambda x: '(%d / %d : ℚ)' % (x.numerator, x.denominator); hh = lambda x: '⟨%s, %s, %s, %d, %d⟩' % (z(x[0]), z(x[1]), z(x[2]), x[3], x[4]); dd = lambda D: '[%s]' % ', '.join('([%s], %d, %d)' % (', '.join('(%d, %d)' % w for w in st), e, w_) for st, e, w_ in D)
def lean_pc(d):
    if d['kind'] == 'F': return 'PcF', '{ d := %s,\n    q := %s, p := %s }' % (dd(d['d']), hh(d['q']), hh(d['p']))
    return 'PcS', '{ d := %s,\n    N := { %s },\n    L := { %s },\n    R := [%s],\n    %s,\n    kK := %s, kH := %s, kA := %s, kY := %s, k5 := %s, k6 := %s, D0 := %s, A := %s, B := %s }' % (dd(d['d']), ', '.join('%s := %s' % (n, qq(d['N'][n])) for n in FI), ', '.join('%s := %s' % (n, qq(d['L'][n])) for n in LI), ', '.join(map(str, d['R'])), ', '.join('%s := %s' % (h, hh(d['H'][n])) for n, h in HP), *(qq(d[n]) for n in ('kK', 'kH', 'kA', 'kY', 'k5', 'k6', 'D0')), d['A'], d['B'])
def tube_text(TT, td, coll, ns, maxp=60, sides=(0, 1)):

    t = time.process_time(); pcs, st, TR = [], dict(tests=0, cone={}, bad={}, why='', at=''), {}
    for sd in sides:
        try: TR[sd] = tree(TT, sd, pcs, maxp, st)
        except Stop: TR[sd] = None; TR['why%d' % sd] = '%s at %s' % (st['why'], st['at'])
    info = dict(tube=TT.name, cls=TT.cls, tests=st['tests'], pieces=len(pcs), secs=time.process_time() - t, closed=[sd for sd in sides if TR[sd]], why={sd: TR.get('why%d' % sd) for sd in sides if not TR[sd]}, win=min([d['win'] for _, d, _ in pcs if d['kind'] == 'C'] or [0]))
    if not info['closed']: return info, None
    used = set(); walk = lambda t_: used.add(t_[1]) if t_[0] == 'leaf' else (walk(t_[3]), walk(t_[4]))
    for sd in info['closed']: walk(TR[sd])
    info['pieces'] = len(used); info['cones'] = sum(1 for i in used if pcs[i][1]['kind'] == 'C'); info['oth'] = 'phase' if all(pcs[i][1]['kind'] == 'F' for i in used) else ('whole %.2f' % min(st['Wm']) if st['W'] else 'pieces'); cl = TT.cls; oth = st.get('W'); othR = st.get('WR'); qt = lambda i: pcs[i][1]['kind'] == 'C' and not oth and bool(othR or 'othR' in pcs[i][1]); F = 'D.K D.wd D.ts6 D.tsY D.c0 D.h0 D.c1 D.h1 D.c2 D.h2 D.cenSt D.radN'
    L = ['/-! tube %s, class %s, sides %s: %d pieces, smallest window of rho %.2f decades -/' % (TT.name, cl, ' '.join('AB'[s] for s in info['closed']), len(used), info['win']), 'namespace %s' % ns, '', 'open CB2 CB2M CB2O MixHoTM.V0 MixTM5 MixTMS MixTMKitsW192 PK2', '', 'noncomputable section', '', '/-- the census record of the tube -/', 'abbrev D : EKSL.L.TubeD := %s' % td, '',
         'theorem tg : tsGood D.K %d D.ts6 = true := by decide +kernel' % TT.DC, 'theorem st0 : streams1 D.K D.wd D.ts6 D.cenSt %d = true := streams1_of tg (by decide +kernel)' % TT.DC, ('theorem hoth : othChk D.K D.hK .%s D.wd D.ts6 D.c0 D.h0 D.c1 D.h1 D.c2 D.h2 D.cenSt D.radN %s = true := by decide +kernel' % (cl, ' '.join(z(v) for v in oth))) if oth and any(pcs[i][1]['kind'] == 'C' for i in used) else ('theorem hoth : othRe D.K D.hK .%s D.wd D.ts6 D.c0 D.h0 D.c1 D.h1 D.c2 D.h2 D.cenSt D.radN %s %s = true := by decide +kernel' % (cl, dd(othR[0]), hh(othR[1]))) if othR and any(pcs[i][1]['kind'] == 'C' for i in used) else '', '']
    if all(pcs[i][0] is TT for i in used): L = [l for l in L if not l.startswith('theorem tg') and not l.startswith('theorem st0')]
    byb = {}
    for i in sorted(used):
        if pcs[i][1]['kind'] == 'F': byb.setdefault(tuple(pcs[i][0].box), {})[pcs[i][2]] = i
    two = {v[0]: v[1] for v in byb.values() if len(v) == 2}; sec = {j: i for i, j in two.items()}
    for i, (Pc, d, sd) in enumerate(pcs):
        if i not in used: continue
        if i in sec: continue
        if i in two:
            j = two[i]; e = pcs[j][1]; whole = Pc is TT; b = 'D.c0 D.h0 D.c1 D.h1 D.c2 D.h2' if whole else ' '.join('(%d)' % v for v in Pc.box); st_ = 'D.cenSt D.radN' if whole else 'cen%d rad%d' % (i, i); L.append('def dd%d : List (List (ℕ × ℕ) × ℕ × ℕ) := %s' % (i, dd(d['d'])))
            if not whole:
                rw = [P.rows(TT.DC, TT.box[2 * x], TT.box[2 * x + 1], Pc.box[2 * x], Pc.box[2 * x + 1]) for x in range(3)]
                L += ['def cen%d : List (List (ℕ × ℕ)) := [%s]' % (i, ', '.join('[%s]' % ', '.join('(%d, %d)' % w for w in x) for x in Pc.cen)), 'def rad%d : List ℕ := [%s]' % (i, ', '.join(map(str, Pc.rad))), *['def rw%d%s : Rw := %s' % (i, 'uCt'[x], rw[x][1]) for x in range(3)], 'theorem s%d : streams1 D.K D.wd D.ts6 cen%d %d = true := streams1_of tg (by decide +kernel)' % (i, i, TT.DC),
                      'theorem q%d : chkF D.wd D.ts6 D.c0 D.h0 D.c1 D.h1 D.c2 D.h2 D.cenSt D.radN %s cen%d rad%d %d rw%du rw%dC rw%dt %d = true := by decide +kernel' % (i, b, i, i, TT.DC, i, i, i, (rw[0][0] * rw[1][0] * rw[2][0]) ** TT.DC)]
            L += ['theorem chk%d : chkP2 D.K D.hK .%s D.wd D.ts6 %s %s dd%d %s %s %s %s = true := by decide +kernel' % (i, cl, b, st_, i, *(hh(x) for x in (d['q'], d['p'], e['q'], e['p'])))]
            for k_, g, X_ in ((i, 'false', 'A'), (j, 'true', 'B')): L += ['theorem k%d : PcO .%s %s %s %s :=' % (k_, cl, g, F, b), '  %s' % ('po_phaseP0 D.hS (chkP2_%s chk%d)' % (X_, i) if whole else 'po_phaseP D.hK D.hS st0 s%d q%d (chkP2_%s chk%d)' % (i, i, X_, i))]
            L.append(''); continue
        ty, tx = lean_pc(d); neg = ' %s' % ('false', 'true')[sd] if d['kind'] == 'F' else ''; ck = 'chkP1' if d['kind'] == 'F' else 'chkS'; whole = Pc is TT; b = 'D.c0 D.h0 D.c1 D.h1 D.c2 D.h2' if whole else ' '.join('(%d)' % v for v in Pc.box); st_ = 'D.cenSt D.radN' if whole else 'cen%d rad%d' % (i, i); L.append('def pc%d : %s :=\n  %s' % (i, ty, tx)); g = 'false' if sd == 0 else 'true'; bn = '(neg : Bool) ' if d['kind'] == 'C' else ''; nv = 'neg' if d['kind'] == 'C' else g
        if not whole:
            rw = [P.rows(TT.DC, TT.box[2 * x], TT.box[2 * x + 1], Pc.box[2 * x], Pc.box[2 * x + 1]) for x in range(3)]
            L += ['def cen%d : List (List (ℕ × ℕ)) := [%s]' % (i, ', '.join('[%s]' % ', '.join('(%d, %d)' % w for w in x) for x in Pc.cen)), 'def rad%d : List ℕ := [%s]' % (i, ', '.join(map(str, Pc.rad))), *['def rw%d%s : Rw := %s' % (i, 'uCt'[x], rw[x][1]) for x in range(3)], 'theorem s%d : streams1 D.K D.wd D.ts6 cen%d %d = true := streams1_of tg (by decide +kernel)' % (i, i, TT.DC),
                  'theorem q%d : chkF D.wd D.ts6 D.c0 D.h0 D.c1 D.h1 D.c2 D.h2 D.cenSt D.radN %s cen%d rad%d %d rw%du rw%dC rw%dt %d = true := by decide +kernel' % (i, b, i, i, TT.DC, i, i, i, (rw[0][0] * rw[1][0] * rw[2][0]) ** TT.DC)]
        if d['kind'] == 'C' and not oth and not othR: L.append('theorem o%d : othChk D.K D.hK .%s D.wd D.ts6 %s %s %s = true := by decide +kernel' % (i, cl, b, st_, ' '.join(z(v) for v in d['oth'])) if 'oth' in d else 'theorem o%d : othRe D.K D.hK .%s D.wd D.ts6 %s %s %s %s = true := by decide +kernel' % (i, cl, b, st_, dd(d['othR'][0]), hh(d['othR'][1])))
        L += ['theorem chk%d : %s D.K D.hK .%s%s D.wd D.ts6 %s %s pc%d = true := by decide +kernel' % (i, ck, cl, neg, b, st_, i), 'theorem k%d %s: %s .%s %s %s %s :=' % (i, bn, 'PcQ' if qt(i) else 'PcO', cl, nv, F, b), '  %s%s' % ('%s D.hS chk%d' % ({'C': 'pq_coneS0' if qt(i) else 'po_coneS0', 'F': 'po_phaseP0'}[d['kind']], i) if whole else '%s D.hK D.hS st0 s%d q%d chk%d' % ({'C': ('pq_coneSW' if othR else 'pq_coneS') if qt(i) else 'po_coneSW' if oth else 'po_coneS', 'F': 'po_phaseP'}[d['kind']], i, i, i), '' if d['kind'] == 'F' else ' hoth' if oth or othR else ' o%d' % i), '']
    def term(t_, g):
        if t_[0] == 'leaf': i = t_[1]; x = 'k%d %s' % (i, g) if pcs[i][1]['kind'] == 'C' else 'k%d' % i; return x if qt(i) else 'pq_of (%s)' % x
        return 'half_%sQ (x1 := %d) (r1 := %d) (x2 := %d) (r2 := %d) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n    (%s)\n    (%s)' % (t_[0], *t_[1], *t_[2], term(t_[3], g), term(t_[4], g))
    for sd in info['closed']:
        g = ('false', 'true')[sd]; L += ['/-- **side %s, every end mass** -/' % 'AB'[sd], 'theorem side%s (T : ℝ) : RLF1.LeafCloseDXrG T (TOGPK.Join.cside .%s D %s) (STRC1.O8.ownC .%s).1 :=' % ('AB'[sd], cl, g, cl), '  side_TQ T .%s D %s %s' % (cl, coll, g), '  (%s)' % term(TR[sd], g), '']
    L += ['end', '', 'end %s' % ns, '']; return info, L
HDR = ['set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', 'set_option linter.all false', 'set_option linter.deprecated false', '']
if __name__ == '__main__':
    F, name, link, out, mod = sys.argv[1:6]
    for TT in EC.tubes([F]):
        if TT.name != name: continue
        k = {'mix1': 1, 'mix2': 2, 'mix3': 3}[TT.cls]; info, L = tube_text(TT, 'EKSL.Ev.COLL.%s.%s.td' % (link, name), 'EKSL.CE.ChartR0CollMix%dV1.collOK' % k, 'CB2MS.%s' % name); print(info)
        if L: open(out, 'w').write('\n'.join(['import EKSL.Ev.COLL.%s' % link, 'import EKSL.CE.ChartR0CollMix%dV1' % k, 'import CB2M.SideQV1', ''] + HDR + ['/-! # %s (coneBoth2 py/ea_cebs_v1.py, 2026-12-23; input 3 hRestAll, collapse sides, every end mass): sides of finished collapse tubes, both end equations, every `T`. Standard axioms only. -/' % mod, ''] + L + ['#print axioms CB2MS.%s.side%s' % (name, 'AB'[s]) for s in info['closed']] + ['']))
