import nshp
from near1 import *
from nshp import bfL
GX = GENX; WA_ = sys.argv[1:]; MYK = ('D', 'R', 'W', 'W0'); G2['WA'] = WA_
_s = open(NB + 'CVWRITE2.py').read(); _s = _s[_s.index("_w = open(B_ + 'ns_write_v3.py')"):_s.rindex("if __name__ == '__main__': main()")]
def rep(a, b, n=1):
    global _s
    assert _s.count(a) == n, (_s.count(a), a[:80]); _s = _s.replace(a, b)
rep("q_ = lambda x: '%d' % x if Fr(x)", "exec(compile(open(B_ + 'ns_words_v1.py').read(), 'ns_words_v1', 'exec'))\nq_ = lambda x: '%d' % x if Fr(x)")

rep("    r = []\n    for i in (0, 1):\n        XT[0] = xt[i]", """    r = []; my = {}
    for i in (0, 1):
        k_ = how[i].split(' ')[0]
        if k_ in ('s', 'Fs', 'D', 'R', 'W', 'W0'):
            try: my[i] = lit_new(P, side, i, k_, xt[i], nm + 'ab'[i])
            except (EN.Fail, AssertionError) as ex: return path, None, 'member %d %s %s' % (i, how[i], str(ex)[:80])
            r.append((my[i][0], None, None, None)); continue
        XT[0] = xt[i]""")
rep("S0, t0 = kx(r[0][3], 'a' + nm, cls); S1, t1 = kx(r[1][3], 'b' + nm, cls);", """km = [my[i][1:] if i in my else kq(r[i][3], 'ab'[i] + nm, cls) for i in (0, 1)]; new = bool(my) or any(x[1].startswith('(.q ') for x in km); S0, t0, S1, t1 = km[0] + km[1]
    if not new: t0, t1 = [x[4:-2] + ')' for x in (t0, t1)]; t0, t1 = [t[len('(.z '):-1] for t in (t0, t1)]
    TS_ = 'C0N.KM.test' if new else 'PKNS.tstP';""")
rep("theorem u%s : PKNS.tstP %s", "theorem u%s : @TS@ %s"); rep("theorem v%s : PKNS.tstP %s", "theorem v%s : @TS@ %s"); rep("  MF2N.%s (cls := .%s) (e := p%s)", "  %s (cls := .%s) (e := p%s)")
rep("'leaf_pieceU' if big else 'leaf_pieceV', cls, nm, Tn, An, Tn, Tn, sd, nm, nm, nm), ''", "'C0N.leaf_pieceM' if new else 'MF2N.leaf_pieceU' if big else 'MF2N.leaf_pieceV', cls, nm, Tn, An, Tn, Tn, sd, nm, nm, nm)).replace('@TS@', TS_), ''")
i = _s.index("return path, '''def h%s : KGNS.PL :="); _s = _s[:i] + 'assert not (new and big)\n    return path, (' + _s[i + len('return path, '):]
rep("'import %s.Phi\\nimport PKNS.T.%s\\nimport MF2N.FastCV%d\\n%s\\n/-! # %s.%s (W1;", "'import %s.Phi\\nimport PKNS.T.%s\\nimport %s\\n%s\\n/-! # %s.%s (W2;"); rep("3 if any('.okU ' in x for x in T_) else 2, HEAD", "'C0N.FastS6' if any('C0N.' in x for x in T_) else 'KGF6.FastM1', HEAD")
rep("import MF2N.FastCV2\\n%s\\nnamespace %s.T%02d", "import C0N.FastS6\\n%s\\nnamespace %s.T%02d")
rep("0 if x == 'out' else 1 if x in ('S', 'FS') else 7", "0 if x == 'out' else 1 if x in ('S', 'XS', 'FS', 's', 'Xs', 'Fs') else 2 if x in ('D', 'R') else 9 if x in ('W', 'W0') else 12 if any(w in x for w in ('Bq', 'B2/', '/I', '/F')) else 7")
def lit_new(P, side, m, how, xt, nm):

    if how in ('s', 'Fs'):
        NS = G2['NS']; G2['FOLDNOW'][0] = how == 'Fs'; G2['XT'][0] = xt
        try: pc = NS['Piece'](G2['TB'], list(P), True); NS['T'].M.E = pc.E; F, st = NS['refine'](pc, False if how == 'Fs' else bool(m), []); q = G2['sgn'](bfL(pc, F, side == 'B').x.g)
        finally: G2['FOLDNOW'][0] = False; G2['XT'][0] = False
        assert q, 'sharp sign'; z = lambda x: '%d' % x if x >= 0 else '(%d)' % x; return pc, '', '(.s %s %s)' % (z(q[0]), z(q[1]))
    assert not xt; pc = piece(P, G2['CUR'][0]); I = nIN(pc, bool(m), side == 'B'); okI(I); assert small(I); l, h = pc.l3, pc.h3
    if how in ('D', 'R'):
        d = tD(I); assert d[0] in ('D', 'R'), d; return pc, '', '(.n (.d %d %d %s %d))' % (l, h, 'true' if d[0] == 'R' else 'false', d[1])
    x = pE(I, 'W'); assert x['ok'], x['why']; full = lambda L: '\n'.join(L).replace('List Wn', 'List DBSWP.WN.Wn') + '\n'
    return pc, full(GX.litL('wl' + nm, '', x)) + full(GX.x2L('w' + nm, x)), '(.n (.w %d %d .f%s %s %s Xw%s wl%s))' % (l, h, x['fb'], GX.mqL(x['MF']), GX.e3L(x['eM']), nm, nm)
_KQ = '''
def wq(c):
    """C5Q0.WQ of a label record: .q X w1 w2 for the words without 1 / Q, .o for all older ones"""
    a, b = (c['way'].split('/') + [''])[:2]
    if a not in ('Bq', 'B2'): return '.o (%s)' % ww(c)
    return '.q %s (.%s %s) %s' % (mo_(c['X']), a.lower(), mo_(c['w1'][1]), '.g' if b == 'G' else '(.%s (%s, %s))' % ((b.lower(),) + tuple(zz_(x) for x in c['d' + b])))
def new_way(c): a, b = (c['way'].split('/') + [''])[:2]; return a in ('I', 'Bq', 'B2') or b == 'F'
def kq(d, nm, cls):
    """(definitions, term of type C0N.KM) of an old kind or of a label with new words"""
    if d[0] == 's' or not any(new_way(c) for c, al in d[3].values()): x, y = kx(d, nm, cls); return x, '(.n (.z %s))' % y
    _, fb, vd, lab = d; L = ['  | %s, %s, %s => %s' % (OWNB[cls][0 if lb == 'own' else 1], z[1], bl((al ** 3).real > 0), wq(c)) for (lb, z), (c, al) in sorted(lab.items())]
    return 'def %s (b2 : Bool) (j : Fin 3) (pos : Bool) : C5Q0.WQ := match b2, j.val, pos with\\n%s\\n  | _, _, _ => .o (.v (.t (.one false ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ [])))\\n' % (nm, '\\n'.join(L)), '(.q (.l .f%s %s %s))' % (fb, bl(vd), nm)
'''
_s = _s.replace("    if not new: t0, t1 = [x[4:-2] + ')' for x in (t0, t1)]; t0, t1 = [t[len('(.z '):-1] for t in (t0, t1)]\n", "    if not new: t0, t1 = [t[len('(.n (.z '):-2] for t in (t0, t1)]\n")
G2['lit_new'] = lit_new; exec(compile(_s, 'CVWRITE2_new', 'exec'), G2); exec(compile(_KQ, 'kq', 'exec'), G2)
