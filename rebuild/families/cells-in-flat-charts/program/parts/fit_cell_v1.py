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
inner / outer at most .4; new inner radii out of the same test.  Only pair boxes of touching boxes (faces, edges, corners) whose direct comparison fails, and pair boxes that the fast form of the check does not take as they are (tubes near its rounding).  The kill of the box is tested again by the generator and by Lean.
Codes: 0 a new file is written (turned or widened pieces); 10 nothing to turn or widen.  OUT/FIT.tsv: the changed pieces."""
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
    _gr = sorted({g for q in PO.map(_grp, prs if len(prs) < 400000 else face, chunksize=8) for g in q if any(PC[k]['N'] == 20 for k in g[0] + g[1])}); _dr = PO.map(_dir, _gr, chunksize=4)
_fail = {k for g, r in _dr if r < .01 for k in g[0] + g[1] if PC[k]['N'] == 20}; say('PAIR groups', len(_gr), 'without a direct comparison', sum(r < .01 for _, r in _dr), 'pair boxes in them', len(_fail))
sys.path[:0] = [d for d in os.environ.get('PYTHONPATH', '').split(':') if d]
import fz_float_v5 as FL
_CD = os.path.abspath(_CDIR) + '/'; LAMS = [int(v) for v in os.environ.get('LAMS', '100000,30000,10000,3000,1000,300,100,30,10,3').split(',')]; _PR = {}
def _wide(k):
    p = PC[k]; b = p['b']; J = int(b['J']); C = b['C']
    if J not in _PR: _PR[J] = FL.prog2(open(_CD + 'CFQ%dJ.lean' % J).read())
    P, O = _PR[J]; L_ = [dict(ci=b['ci'], hi=b['hi_'], cen_st=C['cen_st'], Y_st=C['Y_st'], radN=[l * int(v) for v in C['radN']], rinN=C['rinN']) for l in LAMS]
    r = FL.choose(P, O, None, None, 20, L_, None)
    for l, q, c in zip(LAMS, r, L_):
        if q['nrm'] is not None and q['val'] <= .4: return k, l, c['radN'], [int(v) for v in q['rin']], q['val']
    return k, 1, None, None, None
def _light(k):   # does the fast form of the check take the box as it is (inner radii as given)?
    p = PC[k]; b = p['b']; J = int(b['J']); C = b['C']
    if J not in _PR: _PR[J] = FL.prog2(open(_CD + 'CFQ%dJ.lean' % J).read())
    return k, FL.choose(*_PR[J], None, None, 20, [dict(ci=b['ci'], hi=b['hi_'], cen_st=C['cen_st'], Y_st=C['Y_st'], radN=C['radN'], rinN=C['rinN'])], 'rin')[0]['nrm'] is not None
with mp.get_context('fork').Pool(NP) as PO: _old = {k for k, ok in PO.map(_light, [k for k in range(len(PC)) if PC[k]['N'] == 20], chunksize=2) if not ok}
_need = sorted(_fail | _old); say('PAIR boxes that the fast form does not take as they are', len(_old), 'to widen in all', len(_need))
with mp.get_context('fork').Pool(NP) as PO: _wd = [q for q in PO.map(_wide, _need, chunksize=1) if q[1] > 1]
for k, l, R_, r_, v in _wd: PC[k]['b']['C']['radN'], PC[k]['b']['C']['rinN'] = R_, r_; PC[k]['b']['widened'] = l
say('WIDENED', len(_wd), 'of', len(_need), 'pair boxes, factors', sorted(_c.Counter(q[1] for q in _wd).items()))
if not _nt and not _wd: sys.exit(10)
_w = {q[0]: q for q in _wd}; open(OUT + '/FIT.tsv', 'w').write('#piece\tzeros\tturned by the power k of w = exp(2 pi i / 3)\touter tube times\tnew inner / outer\tcuts\n' + ''.join('%s\t%d\t%d\t%d\t%s\t%s\n' % (PC[a]['n'], PC[a]['nz'], _k[a], _w[a][1] if a in _w else 1, '%.3f' % _w[a][4] if a in _w else '-', PC[a]['key']) for a in sorted(set(_nt) | set(_w))))
H['fitted'] = 'fit_cell_v1: of %d pieces %d turned by the symmetry s, r -> w s, w r (w^3 = 1), %d pair boxes with a wider outer tube' % (len(PC), len(_nt), len(_wd))
with open(_NEW, 'wb') as g_, gzip.GzipFile('', 'wb', 1, g_, 0) as g: pickle.dump(H, g, 4)
say('FITTED: turned', len(_nt), 'pieces (', sum(PC[a]['nz'] == 1 for a in _nt), 'with one zero,', sum(PC[a]['nz'] == 2 for a in _nt), 'with two ), widened', len(_wd), 'pair boxes')
