import nfull
from near1 import *
GX = GENX
_s = open(NB + 'CVWRITE2.py').read(); _s = _s[_s.index("_w = open(B_ + 'ns_write_v3.py')"):_s.rindex("if __name__ == '__main__': main()")]; G2['WA'] = sys.argv[1:]; MYK = ('D', 'R', 'W', 'W0')
def lit_my(P, side, m, how, nm):

    pc = piece(P, G2['CUR'][0]); I = nIN(pc, bool(m), side == 'B'); okI(I); assert small(I); l, h = pc.l3, pc.h3
    if how in ('D', 'R'):
        d = tD(I); assert d[0] in ('D', 'R'), d; return pc, '', '(.d %d %d %s %d)' % (l, h, 'true' if d[0] == 'R' else 'false', d[1])
    x = pE(I, 'W'); assert x['ok'], x['why']; full = lambda L: '\n'.join(L).replace('List Wn', 'List DBSWP.WN.Wn') + '\n'
    return pc, full(GX.litL('wl' + nm, '', x)) + full(GX.x2L('w' + nm, x)), '(.w %d %d .f%s %s %s Xw%s wl%s)' % (l, h, x['fb'], GX.mqL(x['MF']), GX.e3L(x['eM']), nm, nm)
a = "    r = []\n    for i in (0, 1):\n        XT[0] = xt[i]"; assert _s.count(a) == 1
_s = _s.replace(a, "    r = []; my = {}\n    for i in (0, 1):\n        if how[i] in MYK:\n            try: my[i] = lit_my(P, side, i, how[i], nm + 'ab'[i])\n            except (EN.Fail, AssertionError) as ex: return path, None, 'member %d %s %s' % (i, how[i], str(ex)[:80])\n            r.append((my[i][0], None, [], None)); continue\n        XT[0] = xt[i]")
a = "S0, t0 = kx(r[0][3], 'a' + nm, cls); S1, t1 = kx(r[1][3], 'b' + nm, cls);"; assert _s.count(a) == 1
_s = _s.replace(a, "S0, t0 = my[0][1:] if 0 in my else kx(r[0][3], 'a' + nm, cls); S1, t1 = my[1][1:] if 1 in my else kx(r[1][3], 'b' + nm, cls); t0, t1 = [('(.z %s)' % t if my and i not in my else t) for i, t in enumerate((t0, t1))]; TS_ = 'C0N.KN.test' if my else 'PKNS.tstP';")
a = "theorem u%s : PKNS.tstP %s"; assert _s.count(a) == 1; _s = _s.replace(a, "theorem u%s : @TS@ %s").replace("theorem v%s : PKNS.tstP %s", "theorem v%s : @TS@ %s")
a = "'leaf_pieceU' if big else 'leaf_pieceV', cls, nm, Tn, An, Tn, Tn, sd, nm, nm, nm), ''"; assert _s.count(a) == 1
_s = _s.replace("  MF2N.%s (cls := .%s) (e := p%s)", "  %s (cls := .%s) (e := p%s)").replace(a, "'C0N.leaf_pieceN' if my else 'MF2N.leaf_pieceU' if big else 'MF2N.leaf_pieceV', cls, nm, Tn, An, Tn, Tn, sd, nm, nm, nm)).replace('@TS@', TS_), ''")
i = _s.index("return path, '''def h%s : KGNS.PL :="); _s = _s[:i] + 'assert not (my and big)\n    return path, (' + _s[i + len('return path, '):]
_s = _s.replace("import MF2N.FastCV%d\\n%s", "import MF2N.FastCV%d%s\\n%s"); a = "3 if any('.okU ' in x for x in T_) else 2, HEAD"; assert _s.count(a) == 1; _s = _s.replace(a, "3 if any('.okU ' in x for x in T_) else 2, '\\nimport C0N.FastV1' if any('C0N.' in x for x in T_) else '', HEAD")
a = "nm = lambda p: p.replace(':', '_')"; assert _s.count(a) >= 1
_s = _s.replace("import MF2N.FastCV2\\n%s\\nnamespace %s.T%02d", "import MF2N.FastCV2\\nimport C0N.FastV1\\n%s\\nnamespace %s.T%02d")
_s = _s.replace("0 if x == 'out' else 1 if x in ('S', 'FS') else 7", "0 if x == 'out' else 1 if x in ('S', 'FS') else 2 if x in ('D', 'R') else 9 if x in ('W', 'W0') else 7")
G2['lit_my'], G2['MYK'] = lit_my, MYK; exec(compile(_s, 'CVWRITE2_my', 'exec'), G2)
