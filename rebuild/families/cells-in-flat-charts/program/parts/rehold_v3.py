#!/usr/bin/env python3
"""input 33b, region A1, flat charts T(i;j,k) and S(i;j,k)): a cell whose search jumped to ANOTHER zero in a few one-zero boxes (faces with other lists that no turn cures).
The generator text runs up to its list of touching boxes; the zeros of both sides at the middle of every common face are compared up to a turn (s, r -> w^k s, w^k r). Pieces that are joined by equal zeros form sets; a set that meets the LARGEST set at a face without a partner holds the wrong zero (one round); 10 boxes with the wrong zero, 7 right ones behind them).
For every wrong piece: the zero of the neighbour (or of a piece repaired before) is carried from the common face to the middle of its box by Newton in small steps and held there over the whole box by the finished kernel (pk2fast, Kernel.cell: centres of degree 8, inverse of degree 3, exact integer test); when the
box is too large for one tube it is halved (every end box that uses the piece gets its own copies, at most 5 halvings).  The new cell file goes through the usual text step (fit_cell, generator with the kill, converter) and Lean checks everything; nothing is trusted from here.
v3: an end box may hold one zero TWICE (two pieces with the same solution, up to the turn) and lack another one: the piece of the two that serves fewer end boxes is wrong there; the zero that all neighbours have and this box lacks is carried in and held over this end box alone; other end boxes of that piece keep it.  Such boxes are repaired first, in a round of their own.
Codes: 0 written; 10 nothing to repair; 11 a box could not be held (OUT/REHOLD.tsv says which)."""
import sys, os
_GEN, _NEW = sys.argv[1], sys.argv[7]; __file__ = _GEN; _T = open(_GEN).read(); _T = _T[:_T.index("with mp.get_context('fork').Pool(NP) as PO: ND")]
sys.argv = [_GEN] + sys.argv[2:7]; sys.path[:0] = [os.path.dirname(os.path.abspath(_GEN))]
exec(compile(_T, _GEN, 'exec'), globals())
import collections as _c
_W = np.exp(2j * np.pi / 3)
def _turn(x, k): y = np.array(x, complex); y[3:7] = y[3:7] * _W ** k; return y
def _d(x, y): return float(np.max(np.abs(x - y) / np.maximum(np.maximum(np.abs(x), np.abs(y)), 1e-2 * max(np.median(np.abs(x)), 1e-3))))
def _f(t):
    i, j = t; lo, hi = [max(a, b) for a, b in zip(LO[i], LO[j])], [min(a, b) for a, b in zip(HI[i], HI[j])]; P = [(a + b) // 2 for a, b in zip(lo, hi)]
    A_ = [(k, z) for k in LV[i]['ks'] for z in zeros_at(PC[k], values(PC[k], P))]; B_ = [(k, z) for k in LV[j]['ks'] for z in zeros_at(PC[k], values(PC[k], P))]; m, ua, hit = [], [], set()
    for a, x in A_:
        q = sorted((_d(_turn(x, r), y), n_) for n_, (b, y) in enumerate(B_) for r in range(3))
        if q[0][0] < 1e-3: m.append((a, B_[q[0][1]][0])); hit.add(q[0][1])
        else: ua.append((a, x))
    return t, P, m, ua, [(b, y) for n_, (b, y) in enumerate(B_) if n_ not in hit]
with mp.get_context('fork').Pool(NP) as PO: _R = PO.map(_f, face, chunksize=8)
_p = list(range(len(PC)))
def _find(x):
    while _p[x] != x: _p[x] = _p[_p[x]]; x = _p[x]
    return x
for _, _, m, _, _ in _R:
    for a, b in m: _p[_find(a)] = _find(b)
_size = _c.Counter(_find(k) for k in range(len(PC))); _main = _size.most_common(1)[0][0]; _later = 0; _bad = {}; _starts = _c.defaultdict(list); _nun = 0
for t, P, m, ua, ub in _R:
    if not ua and not ub: continue
    _nun += 1
    if len(ua) != 1 or len(ub) != 1: say('FACE WITH MORE THAN ONE ZERO WITHOUT A PARTNER', nm[t[0]], nm[t[1]], len(ua), len(ub)); continue
    (a, x), (b, y) = ua[0], ub[0]
    if _find(a) == _main and _find(b) != _main: w, z = b, x
    elif _find(b) == _main and _find(a) != _main: w, z = a, y
    else: _later += 1; continue   # between two smaller sets (or inside one set): looked at again in the next round
    if PC[w]['N'] != 10: say('THE WRONG PIECE HAS TWO ZEROS', PC[w]['n']); continue
    _bad[w] = 1; _starts[w].append((P, np.array(z)))
_ws = {_find(w) for w in _bad}; _W_ = [k for k in range(len(PC)) if _find(k) in _ws]
say('REHOLD faces with a zero without a partner', _nun, 'sets of pieces', sorted(_size.values(), reverse=True)[:8], 'wrong pieces', len(_W_), 'of them beside a right one', len(_bad), 'faces for a later round', _later)
_use = _c.defaultdict(list)
for _i, _q in enumerate(LV):
    for _k in _q['ks']: _use[_k].append(_i)
def _dup(i):
    P = LV[i]['c']; Z = [(k, z) for k in LV[i]['ks'] for z in zeros_at(PC[k], values(PC[k], P))]
    return i, [(Z[a][0], Z[b][0]) for a in range(len(Z)) for b in range(a + 1, len(Z)) if Z[a][0] != Z[b][0] and min(_d(_turn(Z[a][1], r), Z[b][1]) for r in range(3)) < 1e-6]
with mp.get_context('fork').Pool(NP) as PO: _DU = [r for r in PO.map(_dup, range(len(LV)), chunksize=16) if r[1]]
if _DU: say('END BOXES THAT HOLD ONE ZERO TWICE', len(_DU), [(nm[i].replace(ID, ''), [(PC[a]['n'].replace(ID, ''), PC[b]['n'].replace(ID, '')) for a, b in o]) for i, o in _DU[:6]])
if not _W_ and not _DU: sys.exit(10)
if not _DU and any(PC[k]['N'] != 10 for k in _W_): say('a set of wrong pieces holds pair boxes: not done here'); sys.exit(11)
HK = OB1.Helper(H['rows_tree'], OUT + '/rows'); _K = HK.K; F64 = lambda v: float(Fraction(int(v), 1 << 64))
def _carry(P, x, Q):   # the zero from mass P to mass Q in small steps
    P, Q = np.array([F64(v) for v in P]), np.array([F64(v) for v in Q]); n_ = 24
    while n_ <= 1536:
        z = np.array(x, complex); ok = True
        for s_ in range(n_ + 1):
            z2, r = _K.zero(P + (Q - P) * s_ / n_, z, 30)
            if not np.all(np.isfinite(z2)) or not r < 1e-9 * max(1., float(np.max(np.abs(z2)))) or _d(z2, z) > .15: ok = False; break
            z = z2
        if ok: return z
        n_ *= 4
    return None
def _hold(lo, hi, P, x, dep, ex):   # -> list of (extra cuts, lo, hi, C, c, h, worst) or None
    c, h = [(a + b) // 2 for a, b in zip(lo, hi)], [(b - a) // 2 for a, b in zip(lo, hi)]; z = _carry(P, x, c)
    if z is not None:
        g = _K.cell(np.array([F64(v) for v in c]), np.array([F64(v) for v in h]), z, facs=(1.3, 1.7, 3.), certout=True)
        if g['rc'] == 0 and g.get('cert') and _d(np.array(g['x0']), z) < 1e-6 and (g['worst'] <= .8 or dep >= 4): C = g['cert']; return [(ex, list(lo), list(hi), {q: C[q] for q in ('radN', 'rinN', 'cen_st', 'Y_st')}, c, h, float(g['worst']), z)]
    if dep >= 5: return None
    ax = max(range(3), key=lambda a: h[a] / max(abs(c[a]), 1)); m = i64(float(Fraction(lo[ax] + hi[ax], 1 << 65))); o = []
    if not lo[ax] < m < hi[ax]: return None
    for s_ in (0, 1):
        l2, u2 = list(lo), list(hi); (u2 if s_ == 0 else l2)[ax] = m; r = _hold(l2, u2, P if z is None else c, x if z is None else z, dep + 1, ex + [(ax, float(Fraction(m, 1 << 64)), s_)])
        if r is None: return None
        o += r
    return o
_nkey = lambda q: tuple((int(a), float(m), int(s_)) for a, m, s_ in q['key']); fl_ = lambda w: [F64(t_) for t_ in w]
def _lack(i):   # zeros that a neighbour of end box i has and i lacks: (mass of the common face, zero)
    o = []
    for t, P, _, _, _ in _R:
        if i not in t: continue
        j = t[0] if t[1] == i else t[1]; A_ = [z for k in LV[i]['ks'] for z in zeros_at(PC[k], values(PC[k], P))]
        for k in LV[j]['ks']:
            for z in zeros_at(PC[k], values(PC[k], P)):
                if min(_d(_turn(z, r), y) for y in A_ for r in range(3)) > 1e-3: o.append((P, np.array(z)))
    return o
if _DU:
    _nodes = [q for q in H['nodes'] if q['why'] == 'closed']; assert len(_nodes) == len(LV); _wr = _c.defaultdict(set); _log = []
    for i, o in _DU:
        for a, b in o:
            w = [k for k in (a, b) if PC[k]['N'] == 10]
            if not w: say('BOTH COPIES STAND IN BOXES WITH TWO ZEROS', nm[i]); sys.exit(11)
            _wr[min(w, key=lambda k: (len(_use[k]), k))].add(i)
    for w, D_ in _wr.items():
        b = PC[w]['b']; new = []
        for i in _use[w]:
            q = _nodes[i]; ky0 = [list(t_) for t_ in _nkey(q)]
            if i not in D_: new.append(dict(b, cuts=ky0)); continue
            r = None; L_ = _lack(i)
            for P, z in L_[:6]:
                r = _hold(LV[i]['lo'], LV[i]['hi'], P, z, 0, [])
                if r is not None: break
            if r is None: say('NOT HELD', PC[w]['n'], 'on', nm[i], 'zeros that the neighbours have', len(L_)); sys.exit(11)
            for u in r: ky = ky0 + [list(t_) for t_ in u[0]]; new.append(dict(b, cuts=ky, reheld=1, C=u[3], ci=u[4], hi_=u[5], lo=fl_(u[1]), hi=fl_(u[2]), x0=[[v.real, v.imag] for v in u[7]]))
            if len(r) > 1:
                for u in r: H['nodes'].append(dict(q, key=tuple(tuple(t_) for t_ in ky0 + [list(t_) for t_ in u[0]]), lo=fl_(u[1]), hi=fl_(u[2]), why='closed'))
                q['why'] = 'cut'
            _log.append((PC[w]['n'], len(r), max(u[6] for u in r)))
        H['boxes'] = [x for x in H['boxes'] if x is not b] + new
    open(OUT + '/REHOLD.tsv', 'w').write('#piece\tcopies\tworst ratio of the test\n' + ''.join('%s\t%d\t%.3f\n' % q for q in _log)); say('REHELD', len(_log), 'boxes that held one zero twice, copies', sum(q[1] for q in _log), 'largest ratio %.3f' % max(q[2] for q in _log))
    H['reheld'] = 'rehold_v3: %d end boxes that held one zero twice got the missing zero of their neighbours' % len(_log)
    with open(_NEW, 'wb') as g_, gzip.GzipFile('', 'wb', 1, g_, 0) as g: pickle.dump(H, g, 4)
    say('WRITTEN', _NEW); sys.exit(0)
_box = {k: (PC[k]['lo'], PC[k]['hi']) for k in _W_}; _got, _log = {}, []; todo = [k for k in _W_ if _starts[k]]; seen = set(todo)
_nb = _c.defaultdict(set)
for t, P, m, _, _ in _R:
    for a, b in m:
        if a in _box and b in _box: _nb[a].add((b, tuple(P))); _nb[b].add((a, tuple(P)))
def _try(k):
    for P, x in _starts[k]:
        r = _hold(_box[k][0], _box[k][1], P, x, 0, [])
        if r is not None: return k, r
    return k, None
while todo:
    with mp.get_context('fork').Pool(min(NP, len(todo))) as PO: res = PO.map(_try, todo, chunksize=1)
    todo = []
    for k, r in res:
        _got[k] = r; _log.append((PC[k]['n'], 0 if r is None else len(r), 0. if r is None else max(q[6] for q in r)))
        if r is None: continue
        for b, P in _nb[k]:   # the next wrong piece of the set starts from the repaired zero at the common face
            if b not in seen: seen.add(b); q = min(r, key=lambda q: sum(max(l - p, 0, p - u) / max(h_, 1) for l, p, u, h_ in zip(q[1], P, q[2], q[5]))); _starts[b].append((q[4], q[7])); todo.append(b)
_miss = [k for k in _W_ if _got.get(k) is None]
open(OUT + '/REHOLD.tsv', 'w').write('#piece\tcopies\tworst ratio of the test\n' + ''.join('%s\t%d\t%.3f\n' % q for q in _log)); say('REHELD', len(_W_) - len(_miss), 'of', len(_W_), 'pieces, copies', sum(len(r) for r in _got.values() if r), 'largest ratio', '%.3f' % max([q[2] for q in _log] or [0]))
if _miss: say('NOT HELD', [PC[k]['n'] for k in _miss][:12]); sys.exit(11)
_nkey = lambda q: tuple((int(a), float(m), int(s_)) for a, m, s_ in q['key']); fl_ = lambda w: [F64(t_) for t_ in w]
for k in _W_:
    b, r = PC[k]['b'], _got[k]; b['reheld'] = 1; g_ = lambda q: dict(C=q[3], ci=q[4], hi_=q[5], lo=fl_(q[1]), hi=fl_(q[2]), x0=[[v.real, v.imag] for v in q[7]])
    if len(r) == 1: b.update(g_(r[0])); continue
    K_ = PC[k]['key']; use = [q for q in H['nodes'] if q['why'] == 'closed' and _nkey(q)[:len(K_)] == K_]; new = []   # cut: every end box gets its own copies
    for q in use:
        lo, hi = [i64(v) for v in q['lo']], [i64(v) for v in q['hi']]; parts = [p for p in r if all(max(a, c_) < min(b_, d_) for a, b_, c_, d_ in zip(lo, hi, p[1], p[2]))]
        gone = False
        for p in parts:
            l2, u2 = [max(a, c_) for a, c_ in zip(lo, p[1])], [min(a, c_) for a, c_ in zip(hi, p[2])]; r2 = _hold(l2, u2, p[4], p[7], 3, [])
            if r2 is None: say('NOT HELD on an end box', PC[k]['n']); sys.exit(11)
            for u in r2:
                ex = [(a, F64(v), s_) for a in range(3) for v, s_, on in ((u[2][a], 0, u[2][a] < hi[a]), (u[1][a], 1, u[1][a] > lo[a])) if on]; ky = [list(t_) for t_ in _nkey(q)] + [list(t_) for t_ in ex]; new.append(dict(b, cuts=ky, **g_(u)))
                if ex: gone = True; H['nodes'].append(dict(q, key=tuple(tuple(t_) for t_ in ky), lo=fl_(u[1]), hi=fl_(u[2]), why='closed'))
        if gone: q['why'] = 'cut'   # only when its own halves were written (an end box smaller than the piece's half was lost here once, code 8)
    H['boxes'] = [q for q in H['boxes'] if q is not b] + new
H['reheld'] = 'rehold_v3: %d one-zero pieces held anew with the zero of their neighbours' % len(_W_)
with open(_NEW, 'wb') as g_, gzip.GzipFile('', 'wb', 1, g_, 0) as g: pickle.dump(H, g, 4)
say('WRITTEN', _NEW)
