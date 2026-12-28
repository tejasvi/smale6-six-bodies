#!/usr/bin/env python3
"""FORCED CUTS. Env FORCECUT = NOJOIN.tsv of a generator run on the same file: every end box that uses a box with two zeros named there is halved once along each axis (DCUT halvings, default 3, the axis with the best check first), further only where the kill needs it;
each part gets its own copy of the piece, centres and inverse re-expanded about the new middle (exact, rounded to 2^-64), radii as they are. On a smaller box the check takes a wider tube: fit_cell_v10.py (NEEDONLY=1) measures the need and widens afterwards. Lean checks every piece. Codes: 0 a new file, 10 nothing named."""
import sys, os, math
_GEN, _NEW, _CDIR = sys.argv[1], sys.argv[7], sys.argv[8]; __file__ = _GEN; _T = open(_GEN).read(); _T = _T[:_T.index("with mp.get_context('fork').Pool(NP) as PO: ND")]
sys.argv = [_GEN] + sys.argv[2:7]; sys.path[:0] = [os.path.dirname(os.path.abspath(_GEN))]
_m = "mods = []; blk = {}"; assert _T.count(_m) == 1
exec(compile(_T, _GEN, 'exec'), globals())
import re as _re2, collections as _c
_W3 = math.isqrt(3 << 256); _rnd = lambda num, den: (2 * num + den) // (2 * den)
def _dec(s, n_): return [(lambda f: -(f >> 1) if f & 1 else f >> 1)((int(s) >> (96 * i)) & ((1 << 96) - 1)) for i in range(n_)]
def _enc(L_):
    r = 0
    for i, v in enumerate(L_): e = 2 * abs(v) + (v < 0); assert e < 1 << 96; r |= e << (96 * i)
    return r
for p in PC: p.update(C=dict(cen_st=p['b']['C']['cen_st']), rad=[int(v) for v in p['b']['C']['radN']], rin=[int(v) for v in p['b']['C']['rinN']]); p.pop('D', None)
sys.path[:0] = [d for d in os.environ.get('PYTHONPATH', '').split(':') if d]
import fz_float_v5 as FL
_CD = os.path.abspath(_CDIR) + '/'; _PR = {}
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
def _chk(C, c, h, J):   # inner / outer of the check on this box
    if J not in _PR: _PR[J] = FL.prog2(open(_CD + 'CFQ%dJ.lean' % J).read())
    r = FL.choose(*_PR[J], None, None, 20, [dict(ci=c, hi=h, cen_st=C['cen_st'], Y_st=C['Y_st'], radN=C['radN'], rinN=C['rinN'])], None)[0]; return r['val'] if r['nrm'] is not None else 9.
def _kill0(k): b = PC[k]['b']; return k, _kl(b['C'], [int(v) for v in b['ci']], [int(v) for v in b['hi_']], int(b['J']))[0]
def _cutnode(a):   # end box (lo, hi) of a bad piece -> list of (extra cuts, lo, hi, C, c, h, bound)
    k, lo, hi, dmin = a; b = PC[k]['b']; c, h, J = [int(v) for v in b['ci']], [int(v) for v in b['hi_']], int(b['J']); out = []
    def go(lo, hi, ex, dep):
        C, c2, h2 = _onbox(b['C'], c, h, lo, hi); v, ok = _kl(C, c2, h2, J)
        if (v <= .93 and dep >= dmin) or dep >= 6: out.append((ex, lo, hi, C, c2, h2, v)); return
        best = None
        for ax in range(3):
            m = i64(float(Fraction(lo[ax] + hi[ax], 1 << 65)))
            if not lo[ax] < m < hi[ax]: continue
            vs = []
            for s_ in (0, 1): l2, u2 = list(lo), list(hi); (u2 if s_ == 0 else l2)[ax] = m; C3, c3, h3 = _onbox(b['C'], c, h, l2, u2); vs.append(_kl(C3, c3, h3, J)[0])
            if dep < dmin:   # forced: every axis once, the one with the best check first
                if ax in [e_[0] for e_ in ex[-dep:]] and dep: continue
                w_ = []
                for s_ in (0, 1): l2, u2 = list(lo), list(hi); (u2 if s_ == 0 else l2)[ax] = m; C3, c3, h3 = _onbox(b['C'], c, h, l2, u2); w_.append(_chk(C3, c3, h3, J))
                vs = w_
            if best is None or max(vs) < best[0]: best = (max(vs), ax, m)
        if best is None: out.append((ex, lo, hi, C, c2, h2, v)); return
        _, ax, m = best
        for s_ in (0, 1): l2, u2 = list(lo), list(hi); (u2 if s_ == 0 else l2)[ax] = m; go(l2, u2, ex + [(ax, float(Fraction(m, 1 << 64)), s_)], dep + 1)
    go(list(lo), list(hi), [], 0); return k, out
DC = int(os.environ.get('DCUT', '3')); _nm = {p['n']: a for a, p in enumerate(PC)}; _named = set(_re2.findall(r"'(" + ID + r"p\d+)'", open(os.environ['FORCECUT']).read())); _bk = sorted(_nm[w] for w in _named if w in _nm and PC[_nm[w]]['N'] == 20)
say('FORCED CUTS: pair boxes named', len(_bk)); _ncut = 0; _cutl = []
if not _bk: sys.exit(10)
_nkey = lambda q: tuple((int(a), float(m), int(s_)) for a, m, s_ in q['key']); _dead = set(); _new = []
for k in _bk:
    K_ = PC[k]['key']; use = [q for q in H['nodes'] if q['why'] == 'closed' and _nkey(q)[:len(K_)] == K_]
    with mp.get_context('fork').Pool(min(NP, max(1, len(use)))) as PO: R_ = PO.map(_cutnode, [(k, [i64(v) for v in q['lo']], [i64(v) for v in q['hi']], max(0, DC - int(q.get('fc', 0)))) for q in use], chunksize=1)
    for q, (_, L_) in zip(use, R_):
        for ex, lo, hi, C, c2, h2, v in L_:
            ky = [list(t_) for t_ in _nkey(q)] + [list(t_) for t_ in ex]; fl_ = lambda w: [float(Fraction(t_, 1 << 64)) for t_ in w]; nb = dict(PC[k]['b'], cuts=ky, lo=fl_(lo), hi=fl_(hi), ci=c2, hi_=h2, C=C, cut_from=PC[k]['n']); _new.append(nb); _ncut += 1
            if ex: H['nodes'].append(dict(q, key=tuple(tuple(t_) for t_ in ky), lo=fl_(lo), hi=fl_(hi), why='closed', fc=DC))
        if len(L_) > 1: q['why'] = 'cut'
        _cutl.append((PC[k]['n'], len(L_), max(t_[6] for t_ in L_)))
    _dead.add(id(PC[k]['b']))
H['boxes'] = [b for b in H['boxes'] if id(b) not in _dead] + _new
open(OUT + '/FIT.tsv', 'w').write('#piece\tzeros\tcut\tcopies on end boxes\tlargest bound of the kill\n' + ''.join('%s\t2\tcut\t%d\t%.3f\n' % t_ for t_ in _cutl))
H['fitted'] = str(H.get('fitted', '')) + ' ; fit_cut_v1: %d pair boxes of failed comparisons cut into %d copies on parts of their end boxes' % (len(_bk), _ncut)
with open(_NEW, 'wb') as g_, gzip.GzipFile('', 'wb', 1, g_, 0) as g: pickle.dump(H, g, 4)
say('CUT', len(_bk), 'pair boxes on', len(_cutl), 'end boxes into', _ncut, 'copies, largest bound of the kill now', '%.3f' % max(t_[2] for t_ in _cutl))
