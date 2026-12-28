import inspect
import ea_fix_v1 as F1, ea_arc_v2 as AR
X = None; EMIN = .02; CNT = dict(E=0)
def aw(Pc, sd):
    c = Pc.__dict__.setdefault('_AW', {}); k = (tuple(Pc.box), id(Pc.cen), sd)
    if k not in c: c[k] = AR.arcwin(Pc, sd)
    return c[k]
def xpiece(Pc, sd):
    d, why = OLDX(Pc, sd)
    if d is not None or aw(Pc, sd) < EMIN: return d, why
    y = why
    for D in X.DEG:
        if D < 8 and Pc.DC < D: continue
        L = X.lowt(Pc, D)
        if '_X' not in L.__dict__: L._X = X.with_kit(D, X.RP.run, L)
        R = L._X
        if isinstance(R, str): y = R; continue
        S, y = AR.sideE(R, sd)
        if S is None: continue
        if '_O' not in L.__dict__: L._O = X.with_kit(D, X.othx, L)
        o, y = L._O
        if o is None: continue
        CNT['E'] += 1; return dict(o, kind='X', t='E', X=R, S=S, deg=D, P=L, win=float(S['win'])), None
    return None, y or why
def score(Pc, sd):
    s = OLDS(Pc, sd)
    if s >= 3.: return s
    a = aw(Pc, sd); return max(s, 3. + min(a, 1.)) if a >= EMIN else max(s, a) if a > -8 else s
def install(x):
    global X, OLDX, OLDS
    F1.install(x); X = x; OLDX, OLDS = x.xpiece, x.score; x.xpiece, x.score = xpiece, score; s = inspect.getsource(x.ptext)
    def rep(a, b):
        nonlocal s
        assert s.count(a) == 1, (s.count(a), a); s = s.replace(a, b)
    rep("if TY & {'A', 'C', 'Q'} else []", "if TY & {'A', 'C', 'Q', 'E'} else []")
    rep("            else: L += ['def nc%s_%d : NmC", "            elif d['t'] == 'E': L += ['def ne%s_%d : FKH.NmF :=\\n  %s' % (q, s, AR.lean_ne(d['S'])), 'theorem es%s_%d : FKH.okXF pc%s ne%s_%d (sgB .%s) %s = true := by decide +kernel' % (q, s, q, q, s, cl, g)]; inner = 'FKH.pg_arc%s0 %s chk%s rt%s es%s_%d o%s' % ('F' + R_, hS, q, q, q, s, q)\n            else: L += ['def nc%s_%d : NmC")
    rep("            L += ['theorem k%s%d : PcG @X@ .%s %s %s %s :=' % (tb['tag'], i, cl, g, tb['f'], b), '  %s' % wrap(inner), '']; continue", "            if any(p[1].get('t') == 'E' for p in pcs): inner = ('SCH0.pg_r (%s)' if d['t'] == 'E' else 'SCH0.pg_l (%s)') % inner\n            L += ['theorem k%s%d : PcG @X@ .%s %s %s %s :=' % (tb['tag'], i, cl, g, tb['f'], b), '  %s' % wrap(inner), '']; continue")
    g = x.__dict__; g['AR'] = AR; exec(compile(s, 'ptext_with_E', 'exec'), g)
