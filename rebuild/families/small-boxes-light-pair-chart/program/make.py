#!/usr/bin/env python3
"""make.py MODULE OUT          the Lean text of one module, written to OUT/<path of the module>.lean
make.py --lot LOT OUT        all modules of one lot (for instance 000pmmn0006)
make.py --all OUT [P]        all modules, P processes (default: all processors)
make.py --sums [P]           module TAB SHA-256 of its text for all modules; writes no text
make.py --names              the names of all modules
Reads only ../data and this folder."""
import json, lzma, os, re, sys
for v in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS'): os.environ.setdefault(v, '1')
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.dont_write_bytecode = True; sys.setrecursionlimit(20000)
import numpy as np
from fractions import Fraction as FR
import layout as LY, tables as TB, polys as PL, leaves as LV, marks as MK
try:
    import fast, search, discs; fast.install(search, discs)          # C versions of the small integer functions, when fastforms.so is there
except ImportError: pass
DATA = os.environ.get('TABLES') or os.path.normpath(HERE + '/../data'); NAME = re.compile(r'EKP3Q([BNK])\.KT2a([q1])(\w{6}?)(?:n(\d{4}))?(?:C(\d+)|(Rs))(S\d+|D)?$')
class Given:
    """polynomials that stand in the table: for each output [real, imaginary, errors] or []"""
    def __init__(s, H, Q, d):
        one = lambda q: '⟨%s,\n  %s, %d, %d⟩' % tuple(q) if q else '⟨[], [], 0, 0⟩'; s.h, s.q = ['[%s]' % ',\n '.join(one(q) for q in L) for L in (H, Q)]; s.M = [s.arr(L, k) for L, k in ((H, d[0]), (Q, d[1]))]
    @staticmethod
    def arr(L, d):
        A = np.zeros((2 * len(L), d, d, d), np.int64); R = []
        for i, q in enumerate(L):
            for j in (0, 1):
                for c, r in enumerate(q[j] if q else []):
                    for b, a in enumerate(r): A[2 * i + j, c, b, :len(a)] = a
            R += q[2:] if q else [0, 0]
        return A, R
    defs = LY.Pols.defs
class Store:
    def __init__(s, d): s.d = d; s.ix = json.loads(lzma.open(d + '/index.json.xz').read()); s.other = s.ix.pop('other', {}); s.lots = {}; s.blk = {}; s.f = {}; s.mk = (None, None)
    def read(s, f, o, n):          # one stream of a table (every table is an xz file of many streams)
        if f not in s.f: s.f[f] = open('%s/%s' % (s.d, f), 'rb')
        s.f[f].seek(o); return lzma.decompress(s.f[f].read(n))
    def lot(s, k):
        if k not in s.lots:
            if len(s.lots) > 3: s.lots.clear()
            s.lots[k] = Lot(s, k, json.loads(s.read('boxes.xz', *s.ix[k]['r'])))
        return s.lots[k]
    def diff(s, k, i):
        for f, o, n, B in s.ix[k]['c']:
            if B[0] <= i <= B[-1] and i in B:
                if (f, o) not in s.blk: s.blk.clear(); s.blk[(f, o)] = TB.seven(s.read(f, o, n))
                return TB.unpack(s.blk[(f, o)], B.index(i))
        raise KeyError((k, i))
    def marks(s, k, i):
        """corrections of the matrix leaves of box i (None: the finished box): one list for each case tree"""
        for f, o, n, B in s.ix[k].get('m', []):
            j = -1 if i is None else i
            if j in B:
                if s.mk[0] != (f, o): s.mk = ((f, o), MK.unpack(TB.seven(s.read(f, o, n))))
                return s.mk[1][B.index(j)]
def ends(c, h): return [int(FR(v) * 2 ** 64) for p in zip(c, h) for v in p]
class Lot:
    def __init__(s, st, key, J): s.st, s.key, s.J = st, key, J; s.b = {int(i): r for i, r in J['b'].items()}; s.w = LY.Lot(J['z'], J['n'], J['lab'], J.get('kk', 0), J.get('rn', 'Hs_A1'), J.get('fab') or [0] * 6); s.cur = {}
    posof = lambda s, i: s.b[i]['o']
    def about(s, i): return ends(s.b[i]['c'], s.b[i]['h'])
    def holof(s, i): return any(k[0] == 't' or k[0] == 'c' and s.holof(k[1]) for k in s.b[i].get('k', ()))          # does its kill leave rectangles out? (none of the boxes whose text stands in the table does)
    def cert(s, i):
        """numbers of the certificate of box i"""
        if s.cur.get('i') != i or 'v' not in s.cur: r = s.b[i]; q = TB.predict([float(FR(v)) for v in r['c']], [float(FR(v)) for v in r['h']], r['s']); s.cur = dict(i=i, v=[a + b for a, b in zip(q, s.st.diff(s.key, i))])
        return s.cur['v']
    def polys(s, i):
        """(texts of the two lists, box for the leaves); i = None: the finished box"""
        if s.cur.get('i', 0) == i and 'P' in s.cur: return s.cur['P']
        if i is None: r = s.J['big']; P = Given(*r['P']); s.cur = dict(i=None, P=(P, LV.Box(r['ab'], *P.M))); return s.cur['P']
        r = s.b[i]
        if 'P' in r: P = Given(*r['P']); s.cur = dict(i=i, P=(P, LV.Box(s.about(i), *P.M)), **{k: v for k, v in s.cur.items() if k == 'v' and s.cur.get('i') == i}); return s.cur['P']
        v = s.cert(i); cen = [x for l in range(12) for j in (0, 1) for x in v[330 * l + j:330 * (l + 1):2]]; ab = s.about(i); rad = [2 * x for x in r['r']]; M = [PL.polys(k, cen, ab, rad) for k in 'HQ']
        for q in r.get('d', []):          # last digits that came from another machine
            A, R = M[q[0]]
            if len(q) == 3: R[q[1]] += q[2]
            else: A[tuple(q[1:5])] += q[5]
        P = LY.Pols(M[0], M[1], bool(r['f'])); s.cur['P'] = (P, LV.Box(ab, *M)); return s.cur['P']
    def rec(s, i):
        """record of a box in the words of layout.py"""
        r = s.J['big'] if i is None else s.b[i]; w = r.get('w', []); q = dict(v=r['v'], kit=r.get('q', 'QX'), style=r.get('j', 0), E=r['E'], full=bool(r['f']), bins=r.get('p', []), kids=r['k'], pos=r.get('o'), ab=r['ab'] if i is None else s.about(i)); q['vs'] = w if len(w) == len(q['bins']) else w * len(q['bins'])
        if 'e' in r: q['vd'] = r['e']
        return r, q
    def tree(s, i, r, q):
        """the tree of the shape string; the text of a leaf is computed when it is written"""
        t = r['t']; E = q['E']; x = r.get('x', {}); p = [0, 0, 0]; D = s.st.marks(s.key, i)
        def leaf(j, kind, lo, hi, n):
            def f():
                if str(j) in x: return x[str(j)]
                y = LV.leaf(s.polys(i)[1], s.J['rn'], E, lo, hi, kind, D[n] if D and kind in 'at' else None); assert y, 'a leaf does not hold'; return y
            return f
        def go(lo, hi):
            m = False
            if t[p[0]] == '|': m = True; p[0] += 1
            c = t[p[0]]; p[0] += 1
            if c not in '012345':
                p[1] += 1; p[2] += c in 'at'; return (c, '' if c == '?' else leaf(p[1] - 1, c, lo, hi, p[2] - 1))
            a = int(c)
            if a > 2: a -= 3; e = t.index(';', p[0]); v = int(t[p[0]:e]); p[0] = e + 1
            else: v = (lo[a] + hi[a]) // 2
            put = lambda k: tuple(v if n == a else y for n, y in enumerate(k)); l = go(lo, put(hi)); u = go(put(lo), hi); return ['sp', a, v, l, u, m]
        return LY.Tree(go((-2 ** E,) * 3, (2 ** E,) * 3), E, q['ab'], q['full'], s.J['rn'], q['v'])
    def modules(s, B=None):
        """names of the modules of the lot: of the boxes B, or (B empty) of the finished box and the rectangles; None: all"""
        o = []; w = s.w
        for i in (s.b if B is None else B):
            m = w.nm(i); o.append('EKP3QB.' + m)
            if 'v' in s.b[i]: r, q = s.rec(i); o += ['EKP3QN.' + m] + (['EKP3QN.%sD' % m] if q['bins'] and q['v'] <= 15 else []) + ['EKP3QN.%sS%d' % (m, k + 1) for k in range(len(q['bins']))]
        if B: return o
        if 'big' in s.J: r, q = s.rec(None); o += ['EKP3QK.' + w.box] + (['EKP3QK.%sD' % w.box] if q['bins'] and q['v'] <= 15 else []) + ['EKP3QK.%sS%d' % (w.box, k + 1) for k in range(len(q['bins']))]
        return o + ([w.RS] if 'rects' in s.J else [])
    def text(s, kind, i, tail):
        """kind B tube, N join or its side modules, K finished box, R rectangles; tail '' or 'S<k>' or 'D'"""
        w = s.w
        if kind == 'R': return LY.rects_text(w, s.J['rects'][0], s.J['rects'][1])
        if kind == 'B':
            r = s.b[i]; cen, Y = TB.cert_of(s.cert(i)); ab = s.about(i); C = dict(radN=r['r'] * 2, rinN=r['n'] * 2, pcs=[[((0, 0, 0), ab[2 * a]), (tuple(int(k == a) for k in range(3)), ab[2 * a + 1])] for a in range(3)], cen_st=cen, Y_st=Y); m = w.nm(i); t = LY.box_text(m, r['c'], r['h'], C)
            if not r['b']: return t
            return LY.merged(t, LY.light_tube(m, r['b'], ab) if 'v' not in r else LY.light_part(m, r['b'], r.get('Q', r.get('q', 'QX')), ab, bool(r['f']), s.polys(i)[0]))
        i = None if kind == 'K' else i; r, q = s.rec(i); T = s.tree(i, r, q); m = w.box if i is None else w.nm(i); pk = 'EKP3Q' + kind; P = LazyP(lambda: s.polys(i)[0])
        if tail: n = '%s.%s%s' % (pk, m, tail); return LY.side_modules(w, pk, m, q, T, P, n)[n]
        return LY.finished_text(w, q, T, P, s.posof, s.about, s.holof) if i is None else LY.join_text(w, i, q, T, P, s.posof, s.about, s.holof)
class LazyP:
    def __init__(s, f): s.f = f
    def defs(s, k=''): return s.f().defs(k)
def split(m):
    g = NAME.match(m); assert g, 'not a module of this family: ' + m; k, a, lab, n, c, rs, tail = g.groups()
    if a == '1': return '%sn%s' % (lab, c), 'K', None, tail or ''
    return '%sn%s' % (lab, n), 'R' if rs else k, None if rs else int(c), tail or ''
def text(st, m):
    if m in st.other: return st.read('texts.xz', *st.other[m]).decode()          # the few modules that follow no rule
    k, kind, i, tail = split(m); return st.lot(k).text(kind, i, tail)
def write(st, m, out):
    t = text(st, m); f = '%s/%s.lean' % (out, m.replace('.', '/')); os.makedirs(os.path.dirname(f), exist_ok=True); p = '%s.part%s' % (f, os.urandom(6).hex())          # a name of its own: two calls may write the same module at once
    open(p, 'w', encoding='utf-8').write(t); os.replace(p, f)
_st = None
def part(a):
    """one block of boxes of a lot (or its other modules, or the texts that stand in the table)"""
    global _st
    out, k, B = a; _st = _st or Store(DATA); L = B if k is None else [m for m in _st.lot(k).modules(B) if m not in _st.other]
    if out is None: import hashlib; return ''.join('%s\t%s\n' % (m, hashlib.sha256(text(_st, m).encode()).hexdigest()) for m in L)
    for m in L: write(_st, m, out)
    return len(L)
def parts(st, k): return [b[3][i:i + 8] for b in st.ix[k]['c'] for i in range(0, len(b[3]), 8)] + [[]]
def worker():
    """a worker ends when its parent has ended"""
    import threading, time; p = os.getppid()
    def f():
        while os.getppid() == p: time.sleep(2)
        os._exit(1)
    threading.Thread(target=f, daemon=True).start()
def main():
    A = sys.argv[1:]
    if A[:1] == ['--names']: st = Store(DATA); [print(m) for k in st.ix for m in st.lot(k).modules() if m not in st.other]; [print(m) for m in st.other]
    elif A[:1] == ['--lot'] and len(A) == 3:
        st = Store(DATA); W = [(A[2], A[1], B) for B in parts(st, A[1])] if A[1] in st.ix else []; W += [(A[2], None, [m]) for m in st.other if split(m)[0] == A[1]]; assert W, 'no lot of this name: ' + A[1]; print('modules', sum(map(part, W)))
    elif A[:1] == ['--all'] and len(A) in (2, 3) or A[:1] == ['--sums'] and len(A) < 3:
        import multiprocessing as mp; st = Store(DATA); out = A[1] if A[0] == '--all' else None; n = A[2:3] if out else A[1:2]; W = [(out, k, B) for k in st.ix for B in parts(st, k)] + [(out, None, [m]) for m in st.other]; TB.load(); PL.load(); LV.QI.MX.load()
        with mp.Pool(int(n[0]) if n else None, worker) as p:
            R = p.imap_unordered(part, sorted(W, key=lambda w: -len(w[2])))
            if out: print('modules', sum(R))
            else: [sys.stdout.write(r) for r in R]
    elif len(A) == 2: write(Store(DATA), A[0], A[1])
    else: sys.exit(__doc__)
if __name__ == '__main__': main()
