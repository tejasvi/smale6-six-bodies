import sys, os, time, math; sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0); sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
import ea_cebs_v3 as X3, ea_cebt_v3 as XT3, ea_ceb_v1 as C, ea_piece_v1 as P, ea_oth_v1 as OTH, ea_oth_v2 as OT2, ea_ref_v1 as RF, ea_emit_v1 as EM, ea_hom_v4 as H, ea_low_v1 as LW, ea_cebw_v1 as XW, ea_siz_v1 as SZ, ea_rtx_v1 as RX, ea_hom_v8 as H8, ea_hom_v6 as H6, ea_side_v1 as E, ea_half_v1 as EH, ea_rtp_v1 as RP, ea_php_v1 as PH, ea_rtq_v1 as RQ, ea_qwin_v1 as QW
from ea_side_v1 import ONE, z
LW.MODS[:] = [X3, OT2, OTH, XW, SZ, RX, RP]; XN = "XV"; KN = "(kill_XV T)"; TH = ""; SW = "every end mass"; MODE = "U"; DBOX = float(os.environ.get("DBOX", "9")); HDR = X3.HDR; TMP = XT3.TMP; TM = int(os.environ.get('TREEMAX', '60')); DEEP = int(os.environ.get('DEEP', '7')); DEG = (4, 6, 8); dd, hh = X3.dd, X3.hh
class Stop(Exception): pass
def lowt(Pc, D):
    if D == 8: return Pc
    c = Pc.__dict__.get('_L')
    if c is None or c[0] != (tuple(Pc.box), id(Pc.cen)): c = Pc._L = ((tuple(Pc.box), id(Pc.cen)), {})
    if D not in c[1]: c[1][D] = LW.low(Pc, D)
    return c[1][D]
def with_kit(D, f, *a):
    LW.use(D)
    try: return f(*a)
    finally: LW.use(8)
def fmargin(Pc, sd):

    c = Pc.__dict__.get('_G')
    if c is None or c[0] != (tuple(Pc.box), id(Pc.cen)):
        A, ef, ee = Pc.envs(); pr = H.prg(Pc.cls)
        try: fl = E.frun(A, pr.ins[:pr.n1], ef); v = (fl[67], fl[85])
        except AssertionError: v = None
        c = Pc._G = ((tuple(Pc.box), id(Pc.cen)), v)
    return -1. if c[1] is None else EH.best2(c[1][0], c[1][1] if sd else -c[1][1])[0]
def phase(Pc, sd):
    if fmargin(Pc, sd) <= 1e-9: return None
    for D in DEG:
        if D < 8 and Pc.DC < D: continue
        L = lowt(Pc, D); d = with_kit(D, X3.phase, L, sd)
        if d is not None: return dict(d, deg=D, P=L)
    return None
def cone(Pc):
    why = ''
    for F, X in ((H6.fcone, XW.conew), (H.fcone, X3.cone)):
        w, y = F(Pc)
        if w is None: why = why or y; continue
        for D in DEG:
            if D < 8 and Pc.DC < D: continue
            L = lowt(Pc, D); d, y = with_kit(D, X, L)
            if d is None: why = why or y; continue
            o, m = with_kit(D, OTH.oth, L)
            if o is not None: return dict(d, deg=D, P=L, oth=o), None
            o, m2 = with_kit(D, OT2.oth_re, L)
            if o is not None: return dict(d, deg=D, P=L, othR=o), None
            why = 'OTHER %.2f %.4f' % (min(m), m2)
    m, y = SZ.fmargin(Pc, MODE)
    if m < .98:
        for D in DEG:
            if D < 8 and Pc.DC < D: continue
            L = lowt(Pc, D); d, y = with_kit(D, SZ.piece, L, MODE)
            if d is None: continue
            o, m1 = with_kit(D, OTH.oth, L)
            if o is not None: return dict(d, deg=D, P=L, oth=o), None
            o, m2 = with_kit(D, OT2.oth_re, L)
            if o is not None: return dict(d, deg=D, P=L, othR=o), None
            why = 'OTHER %.2f %.4f' % (min(m1), m2)
    elif m < 12: why = 'SIZ %.2f %s' % (m, why)
    return None, why
def wts(Pc, w): return OTH.weights(Pc) if w.startswith('OTHER') else H8.weights(Pc, w)
def othx(L):
    o, m = OTH.oth(L)
    if o is not None: return dict(oth=o), None
    o, m2 = OT2.oth_re(L); return (dict(othR=o), None) if o is not None else (None, 'OTHER %.2f %.4f' % (min(m), m2))
def flo(Pc):

    k = (tuple(Pc.box), id(Pc.cen)); c = Pc.__dict__.get('_FLO')
    if c is None or c[0] != k:
        A, ef, ee = Pc.envs()
        try: v = E.frun(A, H8.prg(Pc.cls).ins, ef)
        except AssertionError as e: v = str(e)[:44]
        c = Pc._FLO = (k, v)
    return c[1]
def ftest(Pc, sd):

    k = (tuple(Pc.box), id(Pc.cen), sd); c = Pc.__dict__.setdefault('_FT', {})
    if k not in c:
        fl = flo(Pc)
        if isinstance(fl, str): c[k] = (-9., -9., 9e9, fl); Pc.__dict__.setdefault('_FQ', {})[k] = -9.
        else:
            p, yp = PH.phwin(Pc, sd, fl); w, yw = H8.rootwin(Pc, sd, fl); Pc.__dict__.setdefault('_FQ', {})[k] = QW.qwin(Pc, sd, fl)[0]; r = 9e9 if p >= .01 or w >= .02 else RP.smallwin(Pc, sd, fl); c[k] = (p, w, r, yp if p > w else yw)
    return c[k]
def xpiece(Pc, sd):

    p, w, r, why = ftest(Pc, sd); qw = Pc._FQ[tuple(Pc.box), id(Pc.cen), sd]; cand = (['P'] if p >= .01 else []) + (['Q'] if qw >= .03 else []) + (['A'] if w >= .02 else []) + (['C'] if r < .97 else [])
    if not cand: return None, why
    for D in DEG:
        if D < 8 and Pc.DC < D: continue
        L = lowt(Pc, D)
        if '_X' not in L.__dict__: L._X = with_kit(D, RP.run, L)
        X = L._X
        if isinstance(X, str): why = X; continue
        for t in cand:
            S, y = (RP.sideP if t == 'P' else RQ.sideQ if t == 'Q' else RX.sideA if t == 'A' else RX.sideC)(X, sd)
            if S is not None: break
            why = y
        if S is None: continue
        if '_O' not in L.__dict__: L._O = with_kit(D, othx, L)
        o, y = L._O
        if o is None: why = y; continue
        return dict(o, kind='X', t=t, X=X, S=S, deg=D, P=L, win=S['win']), None
    return None, why
def score(Pc, sd):
    if fmargin(Pc, sd) > 1e-9: return 5.
    p, w, r, y = ftest(Pc, sd); qw = Pc._FQ[tuple(Pc.box), id(Pc.cen), sd]
    if w >= .02 or p >= .01 or qw >= .03: return 3. + min(max(w, p, qw), 1.)
    if r < .97: return 3.
    f = lambda v: v if v > -8 else -3. - (1. if 'low' in y else 0.) + .1 * max(-9., min(0., float(y.split()[-1])) if y.split()[-1].replace('.', '').replace('-', '').replace('e', '').isdigit() else -9.)
    return max(f(w), f(p), f(qw), -math.log10(min(r, 1e6)) if r < 8e9 else -99.)
def look(T0, box, sd, st):

    hv = []
    for ax in range(3):
        b = list(box)
        for j in range(3):
            if j != ax: b[2 * j + 1] = max(2, b[2 * j + 1] // 16)
        hv.append(score(P.sub(T0, b), sd) if box[2 * ax + 1] % 2 == 0 else 99.)
    m = min(hv)
    if m < 3.:
        v = sorted(hv)
        if m < v[1] - .15 or m < -2.5: return hv.index(m)
    best = (-1e9, None); base = None
    for ax in range(3):
        if box[2 * ax + 1] % 2: continue
        c, r = box[2 * ax], box[2 * ax + 1] // 2; v = []
        for s in (-1, 1):
            b = list(box); b[2 * ax], b[2 * ax + 1] = c + s * r, r; k = tuple(b); Pc = st['sub'].get(k) or P.sub(T0, b); st['sub'][k] = Pc; q = Pc.__dict__.setdefault('_Z', {}); q[sd] = q[sd] if sd in q else score(Pc, sd); v.append(q[sd])
        t = min(v) + .25 * max(v)
        if t > best[0] + 1e-6: best = (t, ax)
    return best[1]
def lookx(T0, box, sd, st):

    bad = []
    for ax in range(3):
        if box[2 * ax + 1] < 32: continue
        b = list(box)
        for j in range(3):
            if j != ax: b[2 * j + 1] = max(2, b[2 * j + 1] // 16)
        q = P.sub(T0, b); d, w = xpiece(q, sd) if phase(q, sd) is None else (1, None)
        if d is None: bad.append((0 if w.startswith('exact') else -1, score(q, sd), ax))
    if bad: return min(bad)[2]
    best = (-1, 0., None)
    for ax in range(3):
        if box[2 * ax + 1] < 32: continue
        c, r = box[2 * ax], (box[2 * ax + 1] + 1) // 2; e = box[2 * ax + 1] - r; n = 0; v = []
        for s in (-1, 1):
            b = list(box); b[2 * ax], b[2 * ax + 1] = c + s * e, r; k = tuple(b); Pc = st['sub'].get(k) or P.sub(T0, b); st['sub'][k] = Pc; n += phase(Pc, sd) is not None or xpiece(Pc, sd)[0] is not None; v.append(score(Pc, sd))
        if (n, min(v)) > best[:2]: best = (n, min(v), ax)
    return best[2]
def tree(T0, sd, pcs, maxp, st):
    def go(box):
        st['tests'] += 1; key = tuple(box); Pc = st['sub'].get(key) or (T0 if list(box) == list(T0.box) else P.sub(T0, box)); st['sub'][key] = Pc; d = phase(Pc, sd)
        vol = lambda: box[1] * box[3] * box[5] / (T0.box[1] * T0.box[3] * T0.box[5])
        if d is not None: st['vol'] += vol(); pcs.append((Pc, d, sd)); return ('leaf', len(pcs) - 1)
        d, w = xpiece(Pc, sd)
        if d is not None: st['vol'] += vol(); pcs.append((Pc, d, sd)); return ('leaf', len(pcs) - 1)
        if st['tests'] >= 24 and (len(pcs) - st['n0'] + 1) / max(st['vol'], 1e-9) > 4. * (maxp - st['n0']): st['why'] = w; st['at'] = 'early'; raise Stop
        st['why'] = w; st['at'] = ' '.join('%.6f+-%.6f' % (box[2 * i] / ONE, box[2 * i + 1] / ONE) for i in range(3))
        if len(pcs) + 1 >= maxp or st['tests'] > 3 * maxp or min(box[2 * i + 1] / T0.box[2 * i + 1] for i in (0, 1)) < 2 ** -DEEP: raise Stop
        ax = lookx(T0, box, sd, st) if w.startswith('exact') else look(T0, box, sd, st) if not w.startswith('OTHER') else None
        if ax is None: ww = wts(Pc, w); ax = max(range(3), key=lambda i: ww[i] if box[2 * i + 1] % 2 == 0 else -1)
        c, h = box[2 * ax], box[2 * ax + 1]; r = (h + 1) // 2; e = h - r; o = []
        for s in (-1, 1): b = list(box); b[2 * ax], b[2 * ax + 1] = c + s * e, r; o.append((c + s * e, r, go(b)))
        return ('uCt'[ax], (o[0][0], r), (o[1][0], r), o[0][2], o[1][2])
    st['tests'] = 0; st['vol'] = 0.; st['n0'] = len(pcs); return go(list(T0.box))
new = lambda: dict(tests=0, cone={}, bad={}, sub={}, why='', at='')
class Many(Exception): pass
def cover(T0, sides, maxl, st):

    def go(box, sd):
        st['nodes'] += 1; st['at'] = ' '.join('%.6f+-%.6f' % (box[2 * i] / ONE, box[2 * i + 1] / ONE) for i in range(3)); res = {}
        if T0.kit == 'K8':
            Pc = T0 if list(box) == list(T0.box) else P.sub(T0, box)
            for s in sd:
                d = phase(Pc, s)
                if d is not None: st['pcs'].append((Pc, d, s)); res[s] = ('pz', len(st['pcs']) - 1)
        rest = [s for s in sd if s not in res]
        if not rest: return res
        R, why = RF.make(T0, box); st['made'] += 1
        if R is not None:
            pcs, s3, ok = [], new(), {}
            for s in rest:
                n0 = len(pcs)
                try: ok[s] = tree(R, s, pcs, TM + n0, s3)
                except Stop: del pcs[n0:]; s3['cone'] = {k: v for k, v in s3['cone'].items() if v < n0}
            why = s3['why'] or why
            if ok:
                st['refs'].append((R, pcs, s3)); k = len(st['refs']) - 1
                for s, t in ok.items(): res[s] = ('ref', k, t)
            rest = [s for s in rest if s not in ok]
            if not rest: return res
        st['why'] = why or '?'
        if len(st['pcs']) + len(st['refs']) >= maxl or st['made'] > 2 * maxl or min(box[2 * i + 1] / T0.box[2 * i + 1] for i in (0, 1)) < 2 ** -DBOX: raise Many('%s at %s' % (st['why'], st['at']))
        ax = None if R is None or st['why'].startswith('OTHER') else (lookx if st['why'].startswith('exact') else look)(R, list(R.box), rest[0], dict(sub={}))
        if ax is None: w = (RF.axis(T0, box) or XT3.wdeg(T0, box)) if R is None else wts(R, st['why']); ax = max(range(3), key=lambda i: w[i] if box[2 * i + 1] % 2 == 0 else -1e12)
        c, h = box[2 * ax], box[2 * ax + 1]; r = (h + 1) // 2; e = h - r; o = []
        for sg in (-1, 1): b = list(box); b[2 * ax], b[2 * ax + 1] = c + sg * e, r; o.append((c + sg * e, r, go(b, rest)))
        for s in rest: res[s] = ('uCt'[ax], (o[0][0], r), (o[1][0], r), o[0][2][s], o[1][2][s])
        return res
    return go(list(T0.box), list(sides))
def leaves(t):
    if t[0] == 'leaf': return {t[1]}
    return leaves(t[3]) | leaves(t[4])
bx = lambda b: ' '.join('(%d)' % v for v in b)
def ptext(pcs, used, T0, tb, cl):

    L = []; byb = {}; nmx = {}; useX = {}
    for i in sorted(used):
        Pc, d, s = pcs[i]
        if d['kind'] == 'X': useX.setdefault(id(d['X']), []).append(i)
    for i in sorted(used):
        Pc, d, s = pcs[i]
        if d['kind'] == 'F': byb.setdefault((tuple(Pc.box), d['deg']), {})[s] = i
    two = {v[0]: v[1] for v in byb.values() if len(v) == 2}; sec = set(two.values())
    for i in sorted(used):
        if i in sec: continue
        Pc, d, s = pcs[i]; Q, D = d['P'], d['deg']; q = '%s%d' % (tb['tag'], i); first = True
        if d['kind'] == 'X': first = id(d['X']) not in nmx; q = nmx.setdefault(id(d['X']), q)
        direct = Pc is T0 and D == 8 and tb['K'] == 'D.K'; b = tb['box'] if Pc is T0 else bx(Pc.box)
        if direct: K, lok, tl, cr, hS = tb['K'], tb['lok'], 'D.ts6', tb['cen'] + ' ' + tb['rad'], tb['hS']
        else:
            K, lok, tl, cr, hS = 'K%d' % D, 'K%d_lok' % D, 'D.ts6' if D == 8 else 'tl%d' % D, 'cen%s rad%s' % (q, q), 'rfl'; rw = [P.rows(tb['DC'], T0.box[2 * x], T0.box[2 * x + 1], Pc.box[2 * x], Pc.box[2 * x + 1]) for x in range(3)]
            if first: L += ['def cen%s : List (List (ℕ × ℕ)) := [%s]' % (q, ', '.join('[%s]' % ', '.join('(%d, %d)' % w for w in x) for x in Q.cen)), 'def rad%s : List ℕ := [%s]' % (q, ', '.join(map(str, Q.rad))), *['def rw%s%s : Rw := %s' % (q, 'uCt'[x], rw[x][1]) for x in range(3)],
                  'theorem s%s : streams1 %s D.wd D.ts6 cen%s %d = true := streams1_of %s (by decide +kernel)' % (q, tb['K'], q, tb['DC'], tb['tg']), 'theorem q%s : chkF D.wd D.ts6 %s %s %s %s cen%s rad%s %d rw%su rw%sC rw%st %d = true := by decide +kernel' % (q, tb['box'], tb['cen'], tb['rad'], b, q, q, tb['DC'], q, q, q, (rw[0][0] * rw[1][0] * rw[2][0]) ** tb['DC']),
                  'theorem l%s : streams1 %s D.wd %s cen%s %d = true := streams1_of %s (by decide +kernel)' % (q, K, tl, q, tb['DC'] if D == 8 else D, 'tg8' if D == 8 else 'tg%d' % D), 'theorem w%s : lowOK D.wd D.ts6 %s cen%s cen%s = true := by decide +kernel' % (q, tl, q, q)]
        wrap = (lambda x: x) if direct else (lambda x: 'pg_low %s %s %s rfl %s s%s l%s w%s q%s (%s)' % (tb['lok'], tb['hS'], lok, tb['st0'], q, q, q, q, x))
        if i in two:
            e = pcs[two[i]][1]; L += ['def dd%s : List (List (ℕ × ℕ) × ℕ × ℕ) := %s' % (q, dd(d['d'])), 'theorem chk%s : chkP2 %s %s .%s D.wd %s %s %s dd%s %s %s %s %s = true := by decide +kernel' % (q, K, lok, cl, tl, b, cr, q, *(hh(x) for x in (d['q'], d['p'], e['q'], e['p'])))]
            for k_, gn, X_ in ((i, 'false', 'A'), (two[i], 'true', 'B')): L += ['theorem k%s%d : PcG @X@ .%s %s %s %s :=' % (tb['tag'], k_, cl, gn, tb['f'], b), '  %s' % wrap('pg_of_q (pq_of (po_phaseP0 %s (chkP2_%s chk%s)))' % (hS, X_, q))]
            L.append(''); continue
        if d['kind'] == 'X':
            g = ('false', 'true')[s]; X = d['X']; SA, SP, SQ = ({pcs[j][2]: pcs[j][1]['S'] for j in useX[id(X)] if pcs[j][1]['t'] == t} for t in 'APQ'); TY = {pcs[j][1]['t'] for j in useX[id(X)]}
            if first:
                L += ['def pc%s : PzX :=\n  %s' % (q, RX.lean_pz(X))] + (['theorem chk%s : chkX %s %s .%s D.wd %s %s %s pc%s = true := by decide +kernel' % (q, K, lok, cl, tl, b, cr, q)] if TY & {'A', 'C', 'Q'} else []) + ['theorem rt%s : okRt pc%s = true := by decide +kernel' % (q, q),
                      'theorem o%s : othChk %s %s .%s D.wd %s %s %s %s = true := by decide +kernel' % (q, K, lok, cl, tl, b, cr, ' '.join(z(v) for v in d['oth'])) if 'oth' in d else 'theorem o%s : othRe %s %s .%s D.wd %s %s %s %s %s = true := by decide +kernel' % (q, K, lok, cl, tl, b, cr, dd(d['othR'][0]), hh(d['othR'][1]))]
                if SP: L += ['def nb%s : NmA :=\n  %s' % (q, RP.lean_nb(X, SP)), 'def ny%s : NmY :=\n  %s' % (q, RP.lean_ny(X, SP)), 'theorem chy%s : chkY %s %s .%s D.wd %s %s %s pc%s ny%s = true := by decide +kernel' % (q, K, lok, cl, tl, b, cr, q, q), 'theorem bc%s : okAc pc%s nb%s = true := by decide +kernel' % (q, q, q), 'theorem yc%s : okYc pc%s nb%s ny%s = true := by decide +kernel' % (q, q, q, q)]
                if SQ: L += ['def nq%s : NmA :=\n  %s' % (q, RQ.lean_nq(X, SQ)), 'def nz%s : NmQ :=\n  %s' % (q, RQ.lean_nz(X, SQ)), 'theorem bq%s : okAc pc%s nq%s = true := by decide +kernel' % (q, q, q), 'theorem zc%s : okQc pc%s nq%s nz%s = true := by decide +kernel' % (q, q, q, q)]
                if SA: L += ['def na%s : NmA :=\n  %s' % (q, RX.lean_na(X, SA)), 'theorem ac%s : okAc pc%s na%s = true := by decide +kernel' % (q, q, q)]
            R_ = '' if 'oth' in d else 'R'
            if d['t'] == 'A': L.append('theorem as%s_%d : okAs pc%s na%s (sgB .%s) %s = true := by decide +kernel' % (q, s, q, q, cl, g)); inner = 'pg_XV (pg_cone%s0 %s chk%s rt%s ac%s as%s_%d o%s)' % ('X' + R_, hS, q, q, q, q, s, q)
            elif d['t'] == 'Q': L.append('theorem zs%s_%d : okQs pc%s nq%s nz%s (sgB .%s) %s = true := by decide +kernel' % (q, s, q, q, q, cl, g)); inner = 'pg_q%s0 %s chk%s rt%s bq%s zc%s zs%s_%d o%s' % ('X' + R_, hS, q, q, q, q, q, s, q)
            elif d['t'] == 'P': L.append('theorem ys%s_%d : okYs pc%s nb%s ny%s (sgB .%s) %s = true := by decide +kernel' % (q, s, q, q, q, cl, g)); inner = 'pg_ph%s0 %s chy%s rt%s bc%s yc%s ys%s_%d o%s' % ('X' + R_, hS, q, q, q, q, q, s, q)
            else: L += ['def nc%s_%d : NmC :=\n  %s' % (q, s, RX.lean_nc(d['S'])), 'theorem cs%s_%d : okXC pc%s nc%s_%d (sgB .%s) %s = true := by decide +kernel' % (q, s, q, q, s, cl, g)]; inner = 'pg_XV (pg_small%s0 %s chk%s rt%s cs%s_%d o%s)' % ('X' + R_, hS, q, q, q, s, q)
            L += ['theorem k%s%d : PcG @X@ .%s %s %s %s :=' % (tb['tag'], i, cl, g, tb['f'], b), '  %s' % wrap(inner), '']; continue
        ty, tx = XW.lean_pw(d) if d.get('w') else SZ.lean_pz(d) if d.get('z') else X3.lean_pc(d); L.append('def pc%s : %s :=\n  %s' % (q, ty, tx))
        if d['kind'] == 'F': g = ('false', 'true')[s]; L += ['theorem chk%s : chkP1 %s %s .%s %s D.wd %s %s %s pc%s = true := by decide +kernel' % (q, K, lok, cl, g, tl, b, cr, q), 'theorem k%s : PcG @X@ .%s %s %s %s :=' % (q, cl, g, tb['f'], b), '  %s' % wrap('pg_of_q (pq_of (po_phaseP0 %s chk%s))' % (hS, q)), '']; continue
        L.append('theorem o%s : othChk %s %s .%s D.wd %s %s %s %s = true := by decide +kernel' % (q, K, lok, cl, tl, b, cr, ' '.join(z(v) for v in d['oth'])) if 'oth' in d else 'theorem o%s : othRe %s %s .%s D.wd %s %s %s %s %s = true := by decide +kernel' % (q, K, lok, cl, tl, b, cr, dd(d['othR'][0]), hh(d['othR'][1])))
        if d.get('z'): L.append('theorem num%s : ' % q + ('okLq pc%s %s = true := by decide +kernel' % (q, X3.qq(d['num']['k0'])) if d['z'] == 'H' else 'okSq pc%s %s = true := by decide +kernel' % (q, ' '.join(X3.qq(d['num'][n]) for n in ('T0', 'k0', 'b0', 'c0')))))
        inner = (('pg_light%s0 %s chk%s num%s o%s' if d['z'] == 'H' else 'pg_sizes%s0 %s chk%s num%s o%s') % ('' if 'oth' in d else 'R', hS, q, q, q)) if d.get('z') else ('pg_coneW0 %s chk%s o%s' if 'oth' in d else 'pg_coneWR0 %s chk%s o%s') % (hS, q, q) if d.get('w') else 'pg_of_q (pq_of (po_coneS0 %s chk%s o%s))' % (hS, q, q) if 'oth' in d else 'pg_of_q (pq_coneS0 %s chk%s o%s)' % (hS, q, q)
        L += ['theorem chk%s : chk' % q + ('Z' if d.get('z') else 'SW'[d.get('w', 0)]) + ' %s %s .%s D.wd %s %s %s pc%s = true := by decide +kernel' % ( K, lok, cl, tl, b, cr, q), 'theorem k%s (neg : Bool) : PcG @X@ .%s neg %s %s :=' % (q, cl, tb['f'], b), '  %s' % wrap(inner), '']
    return L
def term(t_, g, pcs, tag):
    if t_[0] == 'leaf': i = t_[1]; return 'k%s%d %s' % (tag, i, g) if pcs[i][1]['kind'] == 'C' else 'k%s%d' % (tag, i)
    return 'half_%sG (x1 := %d) (r1 := %d) (x2 := %d) (r2 := %d) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n    (%s)\n    (%s)' % (t_[0], *t_[1], *t_[2], term(t_[3], g, pcs, tag), term(t_[4], g, pcs, tag))
def tube_text0(TT, td, coll, ns, maxp=24, sides=(0, 1)):
    t = time.process_time(); wide = max(TT.rad) / ONE >= 1e-7 or TT.kit != 'K8'; w3 = ''; cl = TT.cls; F = 'D.K D.wd D.ts6 D.tsY D.c0 D.h0 D.c1 D.h1 D.c2 D.h2 D.cenSt D.radN'; TB = dict(K='D.K', lok='D.hK', hS='D.hS', box='D.c0 D.h0 D.c1 D.h1 D.c2 D.h2', cen='D.cenSt', rad='D.radN', f=F, tag='p', tg='tg', st0='st0', DC=TT.DC)
    top = lambda closed, n, m: ['/-! tube %s, class %s, sides %s: %d pieces, %d finer tubes -/' % (TT.name, cl, ' '.join('AB'[s] for s in closed), n, m), 'namespace %s' % ns, '', 'open CB2 CB2M CB2O MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.KG MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2', '', 'noncomputable section', '', '/-- the census record of the tube -/', 'abbrev D : EKSL.L.TubeD := %s' % td, '', 'theorem tg : tsGood D.K %d D.ts6 = true := by decide +kernel' % TT.DC, 'theorem tg8 : tsGood K8 %d D.ts6 = true := by decide +kernel' % TT.DC, 'theorem st0 : streams1 D.K D.wd D.ts6 D.cenSt %d = true := streams1_of tg (by decide +kernel)' % TT.DC, '']
    count = lambda pcs, u: (len(u), sum(1 for i in u if pcs[i][1]['kind'] in 'CX'), ''.join((pcs[i][1].get('t') or 's') + str(pcs[i][1]['deg']) for i in sorted(u) if pcs[i][1]['kind'] in 'CX')[:20])
    if not wide:
        pcs, st, TR, why = [], new(), {}, {}
        for s in sides:
            n0 = len(pcs)
            try: TR[s] = tree(TT, s, pcs, maxp + n0, st)
            except Stop: why[s] = '%s at %s' % (st['why'], st['at']); del pcs[n0:]; st['cone'] = {k: v for k, v in st['cone'].items() if v < n0}
        if len(TR) == len(sides) or max(TT.rad) / ONE < 1e-9:
            closed = sorted(TR); u = set().union(*(leaves(TR[s]) for s in closed)) if closed else set(); n, c, dg = count(pcs, u); info = dict(tube=TT.name, cls=cl, closed=closed, why=why, pieces=n, cones=c, refs=0, secs=time.process_time() - t, win=min([pcs[i][1]['win'] for i in u if pcs[i][1]['kind'] in 'CX'] or [0]), oth='low ' + dg)
            if not closed: return info, [], [], None
            L = top(closed, n, 0) + ptext(pcs, u, TT, TB, cl)
            for s in closed: g = ('false', 'true')[s]; L += ['/-- **side %s, @W@** -/' % 'AB'[s], 'theorem side%s (T : ℝ)@H@ : RLF1.LeafCloseDXrG T (TOGPK.Join.cside .%s D %s) (STRC1.O8.ownC .%s).1 :=' % ('AB'[s], cl, g, cl), '  side_TG T @K@ .%s D %s %s' % (cl, coll, g), '  (%s)' % term(TR[s], g, pcs, 'p'), '']
            return info, [], [], L + ['end', '', 'end %s' % ns, '']
        w3 = 'v3 ' + str(next(iter(why.values()), ''))[:70] + ' | '
    fresh = lambda: dict(nodes=0, made=0, pcs=[], refs=[], why='', at=''); st, out, whyd, ST = fresh(), {}, {}, {}
    try: out = cover(TT, sides, maxp, st)
    except Many as e:
        for s in sides:
            s1 = fresh()
            if len(sides) == 1: whyd[s] = str(e); break
            try: ST[s] = (cover(TT, [s], maxp, s1), s1)
            except Many as e1: whyd[s] = str(e1)
    if ST:
        st = fresh()
        for s, (o, s1) in ST.items():
            a, b = len(st['pcs']), len(st['refs']); mv = lambda q: ('pz', q[1] + a) if q[0] == 'pz' else ('ref', q[1] + b, q[2]) if q[0] == 'ref' else (q[0], q[1], q[2], mv(q[3]), mv(q[4])); st['pcs'] += s1['pcs']; st['refs'] += s1['refs']; out[s] = mv(o[s])
    closed = [s for s in sides if s in out]; UP, UR = set(), {}
    def scan(q):
        if q[0] == 'pz': UP.add(q[1])
        elif q[0] == 'ref': UR.setdefault(q[1], set()).update(leaves(q[2]))
        else: scan(q[3]); scan(q[4])
    for s in closed: scan(out[s])
    tot = [count(st['pcs'], UP)] + [count(st['refs'][k][1], u) for k, u in UR.items()]
    info = dict(tube=TT.name, cls=cl, closed=closed, why={s: w3 + str(whyd.get(s)) for s in sides if s not in out}, pieces=sum(x[0] for x in tot), cones=sum(x[1] for x in tot), refs=len(UR), secs=time.process_time() - t, win=min([st['refs'][k][1][i][1]['win'] for k, u in UR.items() for i in u if st['refs'][k][1][i][1]['kind'] in 'CX'] or [0]), oth='finer ' + ''.join(x[2] for x in tot)[:20])
    if not closed: return info, [], [], None
    imps, PRE, base = [], [], ns.split('.')[-1]; L = top(closed, info['pieces'], info['refs']) + ['theorem hnv : D.body.all C1XL.Ext.noVar = true := by decide +kernel', ''] + ptext(st['pcs'], UP, TT, TB, cl)
    for k in sorted(UR):
        R, pcs, s3 = st['refs'][k]; nm = 'CB2R_%s_%s_%d' % (ns.split('.')[1], base, k); q = 'PK2.' + nm; im, tx = EM.emit(R.cert, cl, nm, TMP); imps += im; PRE += tx; b = bx(R.box); fr = '%s D.wd D.ts6 %s.tsY %s %s.cenSt' % (R.kit, q, b, q); rw = [P.rows(TT.DC, TT.box[2 * x], TT.box[2 * x + 1], R.box[2 * x], R.box[2 * x + 1]) for x in range(3)]
        L += ['/-! finer tube %d -/' % k, 'theorem hT%d : EKSL.L.TubeH %s %s.radN D.body D.outB := by\n  intro q; obtain ⟨y, h1, h2, h3, -⟩ := %s.tube q; exact ⟨y, h1, h2, h3⟩' % (k, fr, q, q), 'theorem sR%d : streams1 %s D.wd D.ts6 %s.cenSt %d = true := streams1_of tg8 (by decide +kernel)' % (k, R.kit, q, TT.DC), *['def rR%d%s : Rw := %s' % (k, 'uCt'[x], rw[x][1]) for x in range(3)],
              'theorem inc%d : chkF D.wd D.ts6 D.c0 D.h0 D.c1 D.h1 D.c2 D.h2 D.cenSt %s.radN %s %s.cenSt D.radN %d rR%du rR%dC rR%dt %d = true := by decide +kernel' % (k, q, b, q, TT.DC, k, k, k, (rw[0][0] * rw[1][0] * rw[2][0]) ** TT.DC)]
        L += ptext(pcs, UR[k], R, dict(K=R.kit, lok=R.kit + '_lok', hS='rfl', box=b, cen=q + '.cenSt', rad=q + '.rinN', f=fr + ' %s.rinN' % q, tag='r%d_' % k, tg='tg8', st0='sR%d' % k, DC=TT.DC), cl)
    def zt(q, s):
        g = ('false', 'true')[s]
        if q[0] == 'pz': return 'ph_of kp%d' % q[1]
        if q[0] == 'ref': R, pcs, s3 = st['refs'][q[1]]; return 'ph_ref hnv D.hK D.hS D.hh0 D.hh1 D.hh2 D.htube %s_lok rfl hT%d (fun q y h1 h2 => PK2.CB2R_%s_%s_%d.loc q y h1 h2) st0 sR%d inc%d (by decide +kernel)\n    (%s)' % (R.kit, q[1], ns.split('.')[1], base, q[1], q[1], q[1], term(q[2], g, pcs, 'r%d_' % q[1]))
        return 'half_%sH (x1 := %d) (r1 := %d) (x2 := %d) (r2 := %d) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n    (%s)\n    (%s)' % (q[0], *q[1], *q[2], zt(q[3], s), zt(q[4], s))
    for s in closed: g = ('false', 'true')[s]; L += ['/-- **side %s, @W@** -/' % 'AB'[s], 'theorem side%s (T : ℝ)@H@ : RLF1.LeafCloseDXrG T (TOGPK.Join.cside .%s D %s) (STRC1.O8.ownC .%s).1 :=' % ('AB'[s], cl, g, cl), '  side_TH T @K@ .%s D %s %s' % (cl, coll, g), '  (%s)' % zt(out[s], s), '']
    return info, list(dict.fromkeys(imps)), PRE, L + ['end', '', 'end %s' % ns, '']

def tube_text(*a, **k):
    i, im, pre, L = tube_text0(*a, **k)
    return i, im, pre, None if L is None else [x.replace('@X@', XN).replace('@K@', KN).replace('@H@', TH).replace('@W@', SW) for x in L]
