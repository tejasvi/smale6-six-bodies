#!/usr/bin/env python3
"""input 33b, region A1; flat charts S(i;j,k) and T(i;j,k)): for a cell whose generator run ended with faces without a join (code 3): (A) all pieces of a cell file get the same copy of their solutions, (B) boxes with two zeros whose outer tube is needlessly thin get a wider one.
(A)
The equations of both charts (unknowns z z z s r r r q q q) are unchanged under s -> w s, r -> w r, w^3 = 1 (equations 2 and 3 are multiplied by w, the other eight stay).  A search may hold one zero in one copy here and in another there; then faces have no
common zero, the generator ends with code 3.  Here: the generator text runs up to its list of touching boxes; the zeros of both sides at the middle of every common face are compared up to a turn; one power k for every piece that fits all faces; the pieces are turned:
  one zero:  centre x_q -> w^k x_q (q = s, r);  inverse Y[a][b] -> w^(k T_a - k t_b) Y[a][b],  T = 1 at s, r, t = 1 at equations 2, 3
  two zeros (unknowns c, v without v_J = 1, D; rows even parts, odd parts):  c_q -> w^(k T_q) c_q, v_q -> w^(k (T_q - T_J)) v_q, D -> w^(2 k T_J) D;  even row b: t_b, odd row b: t_b - T_J
Outer radii stay (|w| = 1), the inner radius of a turned piece may grow to 3/2 of the old one and to 97/100 of the outer one (the check of Lean bounds real and imaginary parts apart); centres and Y are rounded to 2^-64.  Lean checks every piece afterwards, nothing is taken from here.
(B) near a double zero the two zeros of a pair box are g apart (coordinate J); a one-zero box round each has an inner radius of at least about 4e-12 (rounding of the check to 2^-64 times the inverse), so the pair (mean, slopes) comes with an error of 4e-12 / g, and a search that gave the
pair box an outer tube of 3e-11 leaves no room (best with points .99, best with small boxes -.13 to -9).  The same centre and inverse prove the zero alone in a far wider tube: outer radii times lam, the largest lam of LAMS for which the float twin of the check (fz_float_v5) passes with
inner / outer at most .4, else at most .85; new inner radii out of the same test.  Only pair boxes of touching boxes (faces, edges, corners) whose direct comparison fails, and pair boxes that the fast form of the check does not take as they are (tubes near its rounding).  The kill of the box is tested again by the generator and by Lean.
of the 20 tubes of a pair box one alone is too thin, the slope of an unknown r (r is 20 to 50, all others about 1: the error of the small boxes, 1e-8, stands in r); all the others have more than
90 percent room.  The check hardly depends on the tubes of these slopes: 100 times wider moves inner / outer from .809 to .823, where 1.25 times wider in all 20 is refused.  So every pair box taken here gets the outer radii of the slopes of r up to 100 times wider (100, 30, 10, 3: the largest one that moves
the check by at most .06), inner radii out of the same test.
45 to 350 one-zero boxes a part stayed in the slow form) EVERY one-zero box that the fast check does not take with the inner radius as given (.03 of the outer one there, the check needs .15 to .95) gets it anew out of the check; the needed radius jumps up where the outer tube
is a little too wide for the number format of the check, so the outer radii may go down to .85, .7 or .5: the largest one whose needed inner radius (absolute) is at most 1.5 times the smallest.  Only when none passes with .96 the box is cut (C1).
(C) a pair box whose kill the fast form does not take (bound of the varying part against the middle value 1 or more: the box is a little too large) is cut: every end box that uses it gets a copy of its own on the end box alone, centres and inverse re-expanded about the new middle (exact, rounded to 2^-64), radii
as they are, and is halved along the best axis until the bound is at most .93 (at most 6 times).  The other pieces of an end box stay.
Env FAILED = NOJOIN.tsv of a generator run on the same file: only the pair boxes named there are taken, and each gets the widest outer tube with inner / outer at most .92 (the comparison through small boxes had missed by a few percent).
Codes: 0 a new file is written (turned, widened or cut pieces); 10 nothing to turn, widen or cut.  OUT/FIT.tsv: the changed pieces."""
import sys, os, math
_GEN, _NEW, _CDIR = sys.argv[1], sys.argv[7], sys.argv[8]; __file__ = _GEN; _T = open(_GEN).read(); _T = _T[:_T.index("with mp.get_context('fork').Pool(NP) as PO: ND")]
sys.argv = [_GEN] + sys.argv[2:7]; sys.path[:0] = [os.path.dirname(os.path.abspath(_GEN))]
_m = "mods = []; blk = {}"; assert _T.count(_m) == 1
if os.environ.get('FITFIRST') == '1': _T = _T.replace(_m, _m + "\nif not TWO: print(ID, 'no box with two zeros: nothing to fit before the first try'); sys.exit(10)")   # before the first try: only cells with boxes with two zeros
exec(compile(_T, _GEN, 'exec'), globals())
import collections as _c
_W = np.exp(2j * np.pi / 3); _TX = [0, 0, 0, 1, 1, 1, 1, 0, 0, 0]; _TE = [0, 1, 1, 0, 0, 0, 0, 0, 0, 0]
def _turn(x, k): y = np.array(x, complex); y[3:7] = y[3:7] * _W ** k; return y
def _d(x, y): return float(np.max(np.abs(x - y) / np.maximum(np.maximum(np.abs(x), np.abs(y)), 1e-2 * max(np.median(np.abs(x)), 1e-3))))
def _edge(t):
    i, j = t; lo, hi = [max(a, b) for a, b in zip(LO[i], LO[j])], [min(a, b) for a, b in zip(HI[i], HI[j])]; P = [(a + b) // 2 for a, b in zip(lo, hi)]; o = []
    A_ = [(k, z) for k in LV[i]['ks'] for z in zeros_at(PC[k], values(PC[k], P))]; B_ = [(k, z) for k in LV[j]['ks'] for z in zeros_at(PC[k], values(PC[k], P))]
    for a, x in A_:
        q = sorted((_d(_turn(x, r), y), r, b) for b, y in B_ for r in range(3))   # y = turn(x, r)
        if q[0][0] < 1e-3 and (len(q) == 1 or q[1][0] > 10 * q[0][0] or (q[1][1], q[1][2]) == (q[0][1], q[0][2])):
            if q[0][2] != a: o.append((a, q[0][2], q[0][1]))
        else: o.append((a, None, q[0][0]))
    return t, o
with mp.get_context('fork').Pool(NP) as PO: _E = PO.map(_edge, face, chunksize=8)
_adj = _c.defaultdict(set); _un = 0
for _t, _o in _E:
    for a, b, r in _o:
        if b is None: _un += 1; continue
        _adj[a].add((b, r)); _adj[b].add((a, -r % 3))   # after turning by k: k_a = k_b + r
_k = {}; _sz = []; _bad = []
for s0 in range(len(PC)):
    if s0 in _k: continue
    _k[s0] = 0; st = [s0]; mem_ = [s0]
    while st:
        a = st.pop()
        for b, r in _adj[a]:
            v = (_k[a] - r) % 3
            if b not in _k: _k[b] = v; st.append(b); mem_.append(b)
            elif _k[b] != v: _bad.append((a, b, r))
    c0 = _c.Counter(_k[a] for a in mem_).most_common(1)[0][0]
    for a in mem_: _k[a] = (_k[a] - c0) % 3
    _sz.append((len(mem_), sum(_k[a] != 0 for a in mem_)))
say('TURN pieces', len(PC), 'faces', len(face), 'zeros without a clear partner', _un, 'connected sets (pieces, to turn)', _sz[:8], '...' if len(_sz) > 8 else '', 'comparisons that no powers fit', len(_bad))
if _bad: open(OUT + '/TURN_BAD.tsv', 'w').write(''.join('%s\t%s\t%d\n' % (PC[a]['n'], PC[b]['n'], r) for a, b, r in _bad)); _k = {a: 0 for a in _k}   # no powers fit all faces: nothing is turned
_nt = [a for a in range(len(PC)) if _k[a]]
_W3 = math.isqrt(3 << 256); _rnd = lambda num, den: (2 * num + den) // (2 * den)
def _dec(s, n_): return [(lambda f: -(f >> 1) if f & 1 else f >> 1)((int(s) >> (96 * i)) & ((1 << 96) - 1)) for i in range(n_)]
def _enc(L_):
    r = 0
    for i, v in enumerate(L_): e = 2 * abs(v) + (v < 0); assert e < 1 << 96; r |= e << (96 * i)
    return r
def _mul(a, b, e): s = 1 if e == 1 else -1; return _rnd(-(a << 128) - s * b * _W3, 2 << 128), _rnd(s * a * _W3 - (b << 128), 2 << 128)
def _st(p, e):
    e %= 3
    if e == 0: return p
    n_ = max(1, (max(int(p[0]).bit_length(), int(p[1]).bit_length()) + 95) // 96); q = [_mul(x, y, e) for x, y in zip(_dec(p[0], n_), _dec(p[1], n_))]; return type(p)([_enc([x for x, _ in q]), _enc([y for _, y in q])])
def _piece(p, k):
    b = p['b']; C = b['C']; N = p['N']
    if N == 10: X_, E_ = _TX, _TE
    else: J = int(b['J']); TJ = _TX[J]; X_ = _TX + [_TX[q] - TJ for q in range(10) if q != J] + [2 * TJ]; E_ = _TE + [t_ - TJ for t_ in _TE]
    C['cen_st'] = [[_st(t_, k * X_[a]) for t_ in C['cen_st'][a]] for a in range(N)]; C['Y_st'] = [[[_st(t_, k * (X_[a] - E_[c])) for t_ in C['Y_st'][a][c]] for c in range(N)] for a in range(N)]
    if b.get('x0') and len(b['x0']) == N: b['x0'] = [(lambda v: [v.real, v.imag])(complex(*b['x0'][a]) * _W ** (k * X_[a])) for a in range(N)]
    C['rinN'] = [max(int(r), min(3 * int(r) // 2, 97 * int(R) // 100)) for r, R in zip(C['rinN'], C['radN'])]   # the check bounds real and imaginary parts apart: a turned entry may count sqrt(2) times
    b['turned'] = k
for a in _nt: _piece(PC[a], _k[a])

for p in PC: p.update(C=dict(cen_st=p['b']['C']['cen_st']), rad=[int(v) for v in p['b']['C']['radN']], rin=[int(v) for v in p['b']['C']['rinN']]); p.pop('D', None)
# (B) the tubes of pair boxes: faces with the turned pieces, direct comparison
def _grp(t):
    i, j = t; lo, hi = [max(a, b) for a, b in zip(LO[i], LO[j])], [min(a, b) for a, b in zip(HI[i], HI[j])]; sh = set(LV[i]['ks']) & set(LV[j]['ks']); ka, kb = [k for k in LV[i]['ks'] if k not in sh], [k for k in LV[j]['ks'] if k not in sh]
    if not ka and not kb: return []
    for P in grid(lo, hi, (8, 3, 13, 5, 11)):
        g = groups_at(ka, kb, P)
        if g is not None: return [(tuple(x[0]), tuple(x[1])) for x in g]
    return []
def _dir(g):
    la, ha = inter(g[0]); lb, hb = inter(g[1]); lo, hi = [max(x, y) for x, y in zip(la, lb)], [min(x, y) for x, y in zip(ha, hb)]; best = -9e99
    if any(l > h for l, h in zip(lo, hi)): return g, 9.
    for P in grid(lo, hi, (8,)):
        r = direct(g[0], g[1], P); best = max(best, r[0] if r else -9.)
    return g, best
with mp.get_context('fork').Pool(NP) as PO:
    _pq = prs if len(prs) < 400000 else face; _gp = PO.map(_grp, _pq, chunksize=8); _gface = {g for t, q in zip(_pq, _gp) if t in fs for g in q}   # groups of the faces
    _gr = sorted({g for q in _gp for g in q if any(PC[k]['N'] == 20 for k in g[0] + g[1])}); _dr = PO.map(_dir, _gr, chunksize=4)
_fail = {k for g, r in _dr if r < .01 for k in g[0] + g[1] if PC[k]['N'] == 20}; say('PAIR groups', len(_gr), 'without a direct comparison', sum(r < .01 for _, r in _dr), 'pair boxes in them', len(_fail))
sys.path[:0] = [d for d in os.environ.get('PYTHONPATH', '').split(':') if d]
import fz_float_v5 as FL
_CD = os.path.abspath(_CDIR) + '/'; LAMS = [float(v) for v in os.environ.get('LAMS', '100000,30000,10000,3000,1000,300,100,30,10,5,3,2,1.5,1.25').split(',')]; _PR = {}
# (A2) one-zero boxes that were turned: when the fast check does not take the inner radius any more, it is made anew from the check itself (at most .985 of the outer one)
_P1 = FL.prog2(open(_CD + 'CFJ.lean').read())
def _rin1(k):
    b = PC[k]['b']; C = b['C']; q = dict(ci=b['ci'], hi=b['hi_'], cen_st=C['cen_st'], Y_st=C['Y_st'], radN=C['radN'], rinN=C['rinN'])
    if FL.choose(*_P1, None, None, 10, [q], 'rin')[0]['nrm'] is not None: return k, None
    LS = (1., .85, .7, .5); RS = [[int(l * int(v)) for v in C['radN']] for l in LS]; r = FL.choose(*_P1, None, None, 10, [dict(q, radN=R) for R in RS], None); c = [(l, R, t) for l, R, t in zip(LS, RS, r) if t['nrm'] is not None and t['val'] <= .96]
    if not c: return k, 'cut'
    m = min(l * t['val'] for l, _, t in c); l, R, t = next(z for z in c if z[0] * z[2]['val'] <= 1.5 * m)
    return k, (R, [max(min(int(1.03 * int(u)) + 2, 985 * x // 1000), min(int(v), 97 * x // 100)) for u, v, x in zip(t['rin'], C['rinN'], R)], l)
_r1 = []; _o1 = [a for a in range(len(PC)) if PC[a]["N"] == 10] if os.environ.get("NEEDONLY") != "1" else []
if _o1:
    with mp.get_context('fork').Pool(NP) as PO: _r1 = [(k, r) for k, r in PO.map(_rin1, _o1, chunksize=8) if r]
_c1 = [k for k, r in _r1 if r == 'cut']; _r1 = [(k, r) for k, r in _r1 if r != 'cut']
for k, r in _r1: PC[k]['b']['C']['radN'], PC[k]['b']['C']['rinN'] = r[0], r[1]; PC[k]['rad'], PC[k]['rin'] = r[0], r[1]
say('INNER radius made anew for', len(_r1), 'one-zero boxes, turned among them', len(set(_nt) & {k for k, _ in _r1}), ', outer radius times', sorted(_c.Counter(r[2] for _, r in _r1).items()), 'to cut', len(_c1))
def _slopes(k, J, R, rin, v):   # (B2) single slopes wider: those of r together (unknowns 4, 5, 6), then of q1, q2, q3 one by one (7, 8, 9; new in v9: at T(0;1,2) the slope of q3 was up to 25 times too thin for the small boxes, all other 19 tubes had room: c103/bandG, 255 of 255 failed groups); together they move the check by at most .06
    b = PC[k]['b']; C = b['C']; v0 = v; M_ = []
    for nm_, S_, MU in (('r', (4, 5, 6), (100, 30, 10, 3)), ('q1', (7,), (300, 100, 30, 10, 3)), ('q2', (8,), (300, 100, 30, 10, 3)), ('q3', (9,), (300, 100, 30, 10, 3))):
        S = [hpl(J, a) for a in S_ if a != J]
        if not S: continue
        bx = [dict(ci=b['ci'], hi=b['hi_'], cen_st=C['cen_st'], Y_st=C['Y_st'], radN=[m * int(x) if t % 20 in S else int(x) for t, x in enumerate(R)], rinN=rin) for m in MU]
        for m, B_, q in zip(MU, bx, FL.choose(*_PR[J], None, None, 20, bx, None)):
            if q['nrm'] is not None and q['val'] <= max(.6, min(.93, v0 + .06)): rin = [max(int(u), min(int(1.04 * int(w)) + 2, 97 * x // 100)) for u, w, x in zip(rin, q['rin'], B_['radN'])]; R = B_['radN']; v = q['val']; M_.append('%s%d' % (nm_, m)); break
    return (' '.join(M_) or 1), R, rin, v
def _wide(k):   # the most precise form of the check for all widths at once; the converter then looks for the cheapest form that keeps the inner radii given here
    p = PC[k]; b = p['b']; J = int(b['J']); C = b['C']; ls = LAMS + [1.]; hit = None
    if J not in _PR: _PR[J] = FL.prog2(open(_CD + 'CFQ%dJ.lean' % J).read())
    P, O = _PR[J]; r = FL.choose(P, O, None, None, 20, [dict(ci=b['ci'], hi=b['hi_'], cen_st=C['cen_st'], Y_st=C['Y_st'], radN=[int(l * int(v)) for v in C['radN']], rinN=C['rinN']) for l in ls], None)
    for lim in ((.92,) if _more else (.4, .85)):   # a tube with much room inside first; else the widest one that passes (small boxes and one-zero boxes need the outer radius only)
        for l, q in zip(LAMS, r):
            if q['nrm'] is not None and q['val'] <= lim: R = [int(l * int(v)) for v in C['radN']]; f = min(.95, max(.5, 1.03 * q['val'])); hit = (l, R, [int(f * v) for v in R], q['val']); break
        if hit: break
    if os.environ.get("SLOPESONLY") == "1": hit = None   # all tubes as they are, only single slopes wider
    if hit is None:
        q = r[-1]
        if q['nrm'] is None or q['val'] > .95: return k, 1, None, None, None, 1
        hit = (1, [int(v) for v in C['radN']], [int(v) for v in C['rinN']], q['val'])
    l, R, rin, v = hit; m, R, rin, v = _slopes(k, J, R, rin, v)
    return (k, 1, None, None, None, 1) if l == 1 and m == 1 else (k, l, R, rin, v, m)
def _light(k):   # does the fast form of the check take the box as it is (inner radii as given)?
    p = PC[k]; b = p['b']; J = int(b['J']); C = b['C']
    if J not in _PR: _PR[J] = FL.prog2(open(_CD + 'CFQ%dJ.lean' % J).read())
    return k, FL.choose(*_PR[J], None, None, 20, [dict(ci=b['ci'], hi=b['hi_'], cen_st=C['cen_st'], Y_st=C['Y_st'], radN=C['radN'], rinN=C['rinN'])], 'rin')[0]['nrm'] is not None
with mp.get_context('fork').Pool(NP) as PO: _old = {k for k, ok in PO.map(_light, [k for k in range(len(PC)) if PC[k]["N"] == 20 and os.environ.get("NEEDONLY") != "1"], chunksize=2) if not ok}
_more = os.environ.get('FAILED'); _need = sorted(_fail | _old)
if _more: import re as _re2; _nmp = {p['n']: a for a, p in enumerate(PC)}; _need = sorted({_nmp[w] for w in _re2.findall(r"'(" + ID + r'p\d+)' + "'", open(_more).read()) if w in _nmp})
say('PAIR boxes to widen', len(_need), 'out of the list of failed comparisons' if _more else ''); _need = _need; say('PAIR boxes that the fast form does not take as they are', len(_old), 'to widen in all', len(_need))
# for every group without a direct comparison the small boxes are made at the points of the common box and the need of each of the 40 tubes of its pair boxes is read off (inner radius of the data out of the small boxes plus distance of the centres); every tube gets c times its need (c from 5 down to 1.25, the largest with inner / outer at most .94). c102/bandG: the slopes of z3, s, q3, q2, z2 were too thin, each in other boxes, up to 1000 times.
_ND = {}
def _ndg(q):
    ga, gb = q; la, ha = inter(ga); lb, hb = inter(gb); lo, hi = [max(x, y) for x, y in zip(la, lb)], [min(x, y) for x, y in zip(ha, hb)]; ks = [k for k in list(ga) + list(gb) if PC[k]['N'] == 20]; best = None
    if any(l > h for l, h in zip(lo, hi)): return None
    for s, ok in (((8,), .3), ((3, 13), 9e99)):
        for P in grid(lo, hi, s):
            xs = [z for k in ga for z in zeros_at(PC[k], values(PC[k], P))]; h = []
            for x in xs:
                z = HK.box(P, x)
                if z is None: break
                w = dict(N=10, C=z['C'], c=z['c'], h=z['h'], rin=[int(v) for v in z['C']['rinN']]); w['V'] = values(w, P); h.append(w)
            if len(h) < len(xs): continue
            fill(h); D_ = {}
            for k in ks:
                m, V, ix, Y = hfit(k, h, P)
                if Y is None: D_ = None; break
                D_[k] = [Y[t].r + 2 + abs(Y[t].a - V[t]) for t in range(20)] + [Y[t].r + 2 + abs(Y[t].b - V[20 + t]) for t in range(20)]
            if D_ is None: continue
            v = max(n_ / r_ for k in ks for n_, r_ in zip(D_[k], PC[k]['rad']))
            if best is None or v < best[0]: best = (v, D_)
        if best and best[0] < ok: break
    return best
if os.environ.get('NEED', '1') == '1' and _need:
    HK = OB1.Helper(H['rows_tree'], OUT + '/rows'); _ns = set(_need); _gq = [g for g, r in _dr if r < .01 and g in _gface and any(k in _ns for k in g[0] + g[1])]
    with mp.get_context('fork').Pool(NP) as PO: _nq = PO.map(_ndg, _gq, chunksize=2)
    for b_ in _nq:
        if b_ is None: continue
        for k, n_ in b_[1].items(): _ND[k] = n_ if k not in _ND else [max(x, y) for x, y in zip(_ND[k], n_)]
    _q = sorted(max(n_ / r_ for n_, r_ in zip(v, PC[k]['rad'])) for k, v in _ND.items()); say('NEED measured in', len(_gq), 'groups for', len(_ND), 'pair boxes; need / tube at quarters', ['%.3g' % _q[min(len(_q) - 1, i * len(_q) // 4)] for i in range(5)] if _q else '', 'above .8 in', sum(x > .8 for x in _q))
def _wide2(k):
    p = PC[k]; b = p['b']; J = int(b['J']); C = b['C']; nd = _ND.get(k)
    if J not in _PR: _PR[J] = FL.prog2(open(_CD + 'CFQ%dJ.lean' % J).read())
    if nd is not None:
        R = [int(v) for v in C['radN']]; rin = [int(v) for v in C['rinN']]; mx = max(n_ / x for n_, x in zip(nd, R))
        if mx <= .5: return k, 1, None, None, None, 1
        CS = (5., 4., 3., 2.4, 1.9, 1.5, 1.25); bx = [dict(ci=b['ci'], hi=b['hi_'], cen_st=C['cen_st'], Y_st=C['Y_st'], radN=[max(x, int(c * n_) + 4) for x, n_ in zip(R, nd)], rinN=rin) for c in CS]
        for c, B_, q in zip(CS, bx, FL.choose(*_PR[J], None, None, 20, bx, None)):
            if q['nrm'] is not None and q['val'] <= .94: return k, 1, B_['radN'], [max(int(u), min(int(1.04 * int(w)) + 2, 97 * x // 100)) for u, w, x in zip(rin, q['rin'], B_['radN'])], q['val'], 'need x%g' % c
    if nd is None and k not in _old: return k, 1, None, None, None, 1   # only at edges and corners: the chains through the faces do it
    r = _wide(k); return r if r[2] is not None else (k, 1, None, None, None, 'NOT ENOUGH' if nd is not None else 1)
_FORMS = FL.forms; FL.forms = lambda N: [(1., 0, 6, 20, 20), (2., 0, 6, 20, 4), (3., 1, 6, 20, 0)]
with mp.get_context('fork').Pool(NP) as PO: _wa = PO.map(_wide2, _need, chunksize=1); _wd = [q for q in _wa if q[2] is not None]; say("boxes whose need the check does not take", sum(q[5] == "NOT ENOUGH" for q in _wa))
for k, l, R_, r_, v, m_ in _wd: PC[k]['b']['C']['radN'], PC[k]['b']['C']['rinN'] = R_, r_; PC[k]['b']['widened'] = l; PC[k]['b']['slopes'] = m_
say('WIDENED', len(_wd), 'of', len(_need), 'pair boxes, factors', sorted(_c.Counter(q[1] for q in _wd).items()), 'and single slopes by', sorted(_c.Counter(str(q[5]) for q in _wd).items(), key=lambda z: -z[1])[:14], 'largest inner / outer %.3f' % max([q[4] for q in _wd] or [0.]))

# (C) pair boxes without a kill in the fast form
from math import comb as _comb
_M8, _M3 = [tuple(int(v) for v in m) for m in FL.tab(8).m], [tuple(int(v) for v in m) for m in FL.tab(3).m]; _KP = {}
def _tab(al, be):   # al^(m - q) be^q comb(m, q) in fixed point 2^-220, for the three axes
    U_ = 1 << 220; fx = lambda v: (2 * v.numerator * U_ + v.denominator) // (2 * v.denominator); T_ = []
    for a in range(3): T_.append(None if al[a] == 0 and be[a] == 1 else [[fx(_comb(m, q) * al[a] ** (m - q) * be[a] ** q) for q in range(m + 1)] for m in range(9)])
    return T_
def _re(p, T_, ts):   # one packed pair (re, im) of a polynomial in X, X_a = al_a + be_a X'_a
    o = []
    for r in (0, 1):
        d = {m: v << 220 for m, v in zip(ts, _dec(p[r], len(ts))) if v}
        for a in range(3):
            if T_[a] is None: continue
            nd_ = {}
            for m, v in d.items():
                t_ = T_[a][m[a]]
                for q in range(m[a] + 1): mm = m[:a] + (q,) + m[a + 1:]; nd_[mm] = nd_.get(mm, 0) + (v * t_[q] >> 220)
            d = nd_
        o.append(_enc([(d.get(m, 0) + (1 << 219)) >> 220 for m in ts]))
    return type(p)(o)
def _onbox(C, c, h, lo, hi):   # the data of a piece on a smaller box
    c2, h2 = [(a + b) // 2 for a, b in zip(lo, hi)], [(b - a) // 2 for a, b in zip(lo, hi)]; T_ = _tab([Fraction(x - y, z) for x, y, z in zip(c2, c, h)], [Fraction(x, z) for x, z in zip(h2, h)]); N = len(C['cen_st'])
    return dict(C, cen_st=[[_re(t_, T_, _M8) for t_ in C['cen_st'][a]] for a in range(N)], Y_st=[[[_re(t_, T_, _M3) for t_ in C['Y_st'][a][q]] for q in range(N)] for a in range(N)]), c2, h2
def _kl(C, c, h, J):   # bound of the kill (below 1: passes) and whether the check itself passes with the inner radii as given
    if J not in _PR: _PR[J] = FL.prog2(open(_CD + 'CFQ%dJ.lean' % J).read())
    if J not in _KP: _KP[J] = FL.full(*FL.body_of(open(_CD + 'CFQ%dK.lean' % J).read()), 22)
    try: ph, mu = kill2({q: C[q] for q in CQK}, c, h, J)[:2]
    except Exception: return 9., False
    r = FL.choose(*_PR[J], *_KP[J], 20, [dict(ci=c, hi=h, cen_st=C['cen_st'], Y_st=C['Y_st'], radN=C['radN'], rinN=C['rinN'])], 'rin', psi=[[FL.dec(ph[0], 165), FL.dec(mu[0], 165)]])[0]; return (r.get('kill', 9.) if r['nrm'] is not None else 9.), r['nrm'] is not None
def _kill0(k): b = PC[k]['b']; return k, _kl(b['C'], [int(v) for v in b['ci']], [int(v) for v in b['hi_']], int(b['J']))[0]
def _cutnode(a):   # end box (lo, hi) of a bad piece -> list of (extra cuts, lo, hi, C, c, h, bound)
    k, lo, hi = a; b = PC[k]['b']; c, h, J = [int(v) for v in b['ci']], [int(v) for v in b['hi_']], int(b['J']); out = []
    def go(lo, hi, ex, dep):
        C, c2, h2 = _onbox(b['C'], c, h, lo, hi); v, ok = _kl(C, c2, h2, J)
        if v <= .93 or dep == 6: out.append((ex, lo, hi, C, c2, h2, v)); return
        best = None
        for ax in range(3):
            m = i64(float(Fraction(lo[ax] + hi[ax], 1 << 65)))
            if not lo[ax] < m < hi[ax]: continue
            vs = []
            for s_ in (0, 1): l2, u2 = list(lo), list(hi); (u2 if s_ == 0 else l2)[ax] = m; C3, c3, h3 = _onbox(b['C'], c, h, l2, u2); vs.append(_kl(C3, c3, h3, J)[0])
            if best is None or max(vs) < best[0]: best = (max(vs), ax, m)
        if best is None: out.append((ex, lo, hi, C, c2, h2, v)); return
        _, ax, m = best
        for s_ in (0, 1): l2, u2 = list(lo), list(hi); (u2 if s_ == 0 else l2)[ax] = m; go(l2, u2, ex + [(ax, float(Fraction(m, 1 << 64)), s_)], dep + 1)
    go(list(lo), list(hi), [], 0); return k, out
with mp.get_context('fork').Pool(NP) as PO: _k0 = PO.map(_kill0, [k for k in range(len(PC)) if PC[k]['N'] == 20], chunksize=1)
_bk = [k for k, v in _k0 if v >= .97]; say('PAIR boxes whose kill the fast form does not take', len(_bk), 'bounds', ['%.3f' % v for k, v in _k0 if v >= .97][:12]); _ncut = 0; _cutl = []
if _bk and K7:
    _nkey = lambda q: tuple((int(a), float(m), int(s_)) for a, m, s_ in q['key']); _dead = set(); _new = []
    for k in _bk:
        K_ = PC[k]['key']; use = [q for q in H['nodes'] if q['why'] == 'closed' and _nkey(q)[:len(K_)] == K_]
        with mp.get_context('fork').Pool(min(NP, max(1, len(use)))) as PO: R_ = PO.map(_cutnode, [(k, [i64(v) for v in q['lo']], [i64(v) for v in q['hi']]) for q in use], chunksize=1)
        for q, (_, L_) in zip(use, R_):
            for ex, lo, hi, C, c2, h2, v in L_:
                ky = [list(t_) for t_ in _nkey(q)] + [list(t_) for t_ in ex]; fl_ = lambda w: [float(Fraction(t_, 1 << 64)) for t_ in w]; nb = dict(PC[k]['b'], cuts=ky, lo=fl_(lo), hi=fl_(hi), ci=c2, hi_=h2, C=C, cut_from=PC[k]['n']); _new.append(nb); _ncut += 1
                if ex: H['nodes'].append(dict(q, key=tuple(tuple(t_) for t_ in ky), lo=fl_(lo), hi=fl_(hi), why='closed'))
            if len(L_) > 1: q['why'] = 'cut'
            _cutl.append((PC[k]['n'], len(L_), max(t_[6] for t_ in L_)))
        _dead.add(id(PC[k]['b']))
    H['boxes'] = [b for b in H['boxes'] if id(b) not in _dead] + _new; say('CUT', len(_bk), 'pair boxes into', _ncut, 'copies on end boxes, largest bound now', '%.3f' % max(t_[2] for t_ in _cutl))
# (C1) turned one-zero boxes that the fast check takes with no inner radius (thin margin before the turn): copies on halves of their end boxes until inner / outer is at most .9
def _t1(C, c, h):
    r = FL.choose(*_P1, None, None, 10, [dict(ci=c, hi=h, cen_st=C['cen_st'], Y_st=C['Y_st'], radN=C['radN'], rinN=C['rinN'])], None)[0]
    return (r['val'], [min(int(1.02 * int(u)) + 2, 985 * int(R) // 1000) for u, R in zip(r['rin'], C['radN'])]) if r['nrm'] is not None else (9., None)
def _cut1(a):
    k, lo, hi = a; b = PC[k]['b']; c, h = [int(v) for v in b['ci']], [int(v) for v in b['hi_']]; out = []
    def go(lo, hi, ex, dep):
        C, c2, h2 = _onbox(b['C'], c, h, lo, hi); v, rin = _t1(C, c2, h2)
        if v <= .9 or dep == 6: out.append((ex, lo, hi, dict(C, rinN=rin) if rin else C, c2, h2, v)); return
        best = None
        for ax in range(3):
            m = i64(float(Fraction(lo[ax] + hi[ax], 1 << 65)))
            if not lo[ax] < m < hi[ax]: continue
            vs = []
            for s_ in (0, 1): l2, u2 = list(lo), list(hi); (u2 if s_ == 0 else l2)[ax] = m; C3, c3, h3 = _onbox(b['C'], c, h, l2, u2); vs.append(_t1(C3, c3, h3)[0])
            if best is None or (max(vs), sum(vs)) < best[0]: best = ((max(vs), sum(vs)), ax, m)
        if best is None: out.append((ex, lo, hi, C, c2, h2, v)); return
        _, ax, m = best
        for s_ in (0, 1): l2, u2 = list(lo), list(hi); (u2 if s_ == 0 else l2)[ax] = m; go(l2, u2, ex + [(ax, float(Fraction(m, 1 << 64)), s_)], dep + 1)
    go(list(lo), list(hi), [], 0); return k, out
_n1 = 0
if _c1 and K7:
    _nkey = lambda q: tuple((int(a), float(m), int(s_)) for a, m, s_ in q['key']); _dead1 = set(); _new1 = []; _worst1 = 0.
    for k in _c1:
        K_ = PC[k]['key']; use = [q for q in H['nodes'] if q['why'] == 'closed' and _nkey(q)[:len(K_)] == K_]
        with mp.get_context('fork').Pool(min(NP, max(1, len(use)))) as PO: R_ = PO.map(_cut1, [(k, [i64(v) for v in q['lo']], [i64(v) for v in q['hi']]) for q in use], chunksize=1)
        for q, (_, L_) in zip(use, R_):
            for ex, lo, hi, C, c2, h2, v in L_:
                ky = [list(t_) for t_ in _nkey(q)] + [list(t_) for t_ in ex]; fl_ = lambda w: [float(Fraction(t_, 1 << 64)) for t_ in w]; _new1.append(dict(PC[k]['b'], cuts=ky, lo=fl_(lo), hi=fl_(hi), ci=c2, hi_=h2, C=C, cut_from=PC[k]['n'])); _n1 += 1; _worst1 = max(_worst1, v)
                if ex: H['nodes'].append(dict(q, key=tuple(tuple(t_) for t_ in ky), lo=fl_(lo), hi=fl_(hi), why='closed'))
            if len(L_) > 1: q['why'] = 'cut'
        _dead1.add(id(PC[k]['b']))
    H['boxes'] = [b for b in H['boxes'] if id(b) not in _dead1] + _new1; say('CUT', len(_c1), 'one-zero boxes into', _n1, 'copies on end boxes, largest inner / outer now', '%.3f' % _worst1)
if not _nt and not _wd and not _ncut and not _n1 and not _r1: sys.exit(10)
_w = {q[0]: q for q in _wd}; open(OUT + '/FIT.tsv', 'w').write('#piece\tzeros\tturned by the power k of w = exp(2 pi i / 3)\touter tube times\tnew inner / outer\tcuts\n' + ''.join('%s\t%d\t%d\t%g\t%s\t%s\n' % (PC[a]['n'], PC[a]['nz'], _k[a], _w[a][1] if a in _w else 1, '%.3f slopes %s' % (_w[a][4], _w[a][5]) if a in _w else '-', PC[a]['key']) for a in sorted(set(_nt) | set(_w))))
if _r1: open(OUT + '/FIT.tsv', 'a').write(''.join('%s\t1\t0\t%g\tnew inner radius\touter radius times\n' % (PC[k]['n'], r[2]) for k, r in _r1))
if _cutl: open(OUT + '/FIT.tsv', 'a').write(''.join('%s\t2\tcut\t%d\t%.3f\tcopies on end boxes, largest bound of the kill\n' % t_ for t_ in _cutl))
H['fitted'] = 'fit_cell_v10: of %d pieces %d turned by the symmetry s, r -> w s, w r (w^3 = 1), %d pair boxes with a wider outer tube (slopes of r up to 100 times), %d pair boxes cut into %d' % (len(PC), len(_nt), len(_wd), len(_bk), _ncut)
with open(_NEW, 'wb') as g_, gzip.GzipFile('', 'wb', 1, g_, 0) as g: pickle.dump(H, g, 4)
say('FITTED: new inner radius', len(_r1), 'one-zero boxes, turned', len(_nt), 'pieces (', sum(PC[a]['nz'] == 1 for a in _nt), 'with one zero,', sum(PC[a]['nz'] == 2 for a in _nt), 'with two ), widened', len(_wd), 'pair boxes, cut', len(_bk), 'pair boxes into', _ncut)
