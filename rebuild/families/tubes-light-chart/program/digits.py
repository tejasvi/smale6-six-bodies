"""digits.py : reads the whole numbers of the certificates out of a text of the package GCPL and gives the seven unknowns as polynomials with rounded, packed coefficients, in the long or in the short form."""
import re, ast, os, sys, ctypes
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import polynomials as T, newton as CC, rows as GP
NM = {'A': ('A', 1), 'B': ('B', 1), 'Cp': ('C', 1), 'Cm': ('C', -1), 'D2p': ('D2', 1), 'D2m': ('D2', -1), 'D1p': ('D1', 1), 'D1m': ('D1', -1)}
MON6 = [(a, b, c) for a in range(7) for b in range(7 - a) for c in range(7 - a - b)]; KIT = []; ROW = {}
def packed(w, L, D, words):
    """the centre polynomials of the form with packed numbers: w bits a coefficient, the imaginary part from bit L on, the terms in the order of the kit of degree D"""
    M = T.monos(D); f = lambda N: {m: ((N >> (w * i)) & ((1 << w) - 1)) - (1 << (w - 1)) for i, m in enumerate(M)}; assert L == w * len(M); return [(f(N & ((1 << L) - 1)), f(N >> L)) for N in (int(x, 16) for x in words)]
def certificates(text):
    """the certificates of the text of a module GCPL.*: number -> dict(kind, orders of the Newton steps, kits, numbers).
    Two forms occur: start values, from which the Newton steps give the centre (x0, y0), and the centre itself as packed numbers (X)"""
    o = {}; V = {m.groups()[:2]: m.group(3) for m in re.finditer(r'^(?:noncomputable )?def (c\d+)_(pc|h|x0|y0|rR|rI) : [^:]*:= (.*)$', text, re.M)}; lit = lambda c, k: ast.literal_eval(V[c, k])
    OK = {m.group(1): m for m in re.finditer(r'^theorem (c\d+)_ok : \(checkE (K\d+) (K\d+) (K(\d+)) (K(\d+)) \S+ \S+ 3 7 GCPC\.prog(\w+) GCPC\.out(\w+) ', text, re.M)}
    for m in re.finditer(r'^(?:noncomputable )?def (c\d+)_nw : List CT × List \(List CT\) := (?:newton Ks 3 7 (\d+) (\d+) \S+ \S+ \S+ \S+ GCPC\.prog(\w+) GCPC\.out(\w+)|\(CVF1\.LCB\.unLB K(\d+) CVF1\.LCB\.pos\d+_192 (\d+) 0 (\d+) \[([0-9a-fx, ]+)\], CVF1\.LCB\.unMB .*\))$', text, re.M):
        c = m.group(1); k = OK.get(c)
        if not k: continue
        kind = k.group(8); cd, yd = int(k.group(5)), int(k.group(7)); assert kind == k.group(9)
        if m.group(2): assert (int(m.group(2)), int(m.group(3)), m.group(4), m.group(5)) == (cd, yd, kind, kind); how = {x: lit(c, x) for x in ('x0', 'y0')}
        else: assert int(m.group(6)) == cd; how = dict(X=packed(int(m.group(7)), int(m.group(8)), cd, m.group(9).split(', ')))
        o[c] = dict(kind=kind, cd=cd, yd=yd, kits=(k.group(2), k.group(3), k.group(4), k.group(6)), **{x: lit(c, x) for x in ('pc', 'h', 'rR', 'rI')}, **how)
    return o
def cut(P, rad):
    k = max(0, rad.bit_length() - 10); o, err = {}, 0
    for m in P: v = P[m]; r = ((v + (1 << (k - 1))) >> k) << k if k else v; err += abs(v - r); o[m] = r
    return o, err
def pack(P): assert all(sum(m) <= 6 for m, v in P.items() if v); return sum((P.get(m, 0) + (1 << 95)) << (96 * j) for j, m in enumerate(MON6))
def low(D, E, r):
    """the short form: only the terms up to degree 3, the others go into the radius"""
    s = lambda P: sum(abs(v) for m, v in P.items() if sum(m) > 3); f = lambda P: {m: v for m, v in P.items() if sum(m) <= 3}
    return f(D), f(E), r + max(s(D), s(E)) + 1
def digits(q, short=False):
    """seven triples (packed real part, packed imaginary part, radius)"""
    return [(pack(D), pack(E), r) for D, E, r in (low(*x) if short else x for x in centre(q))]
def centre(q):
    """seven triples (rounded real part, rounded imaginary part, radius)"""
    o = []; C = q['X'] if 'X' in q else newton(q); assert len(C) == 7
    for (P, R), a, b in zip(C, q['rR'], q['rI']):
        r = max(a, b); D, e1 = cut(P, r); E, e2 = cut(R, r); o.append((D, E, max(a + e1, b + e2) + 4))
    return o
FAST = ctypes.CDLL(os.path.abspath(os.environ['CENTRE'])) if os.environ.get('CENTRE') else None
def fast(q):
    """the same as newton(q) by the C program centre.c; None if a number could become too large for it"""
    b = lambda l: b''.join(v.to_bytes(24, 'little', signed=True) for v in l); PG, OU = ROW[q['kind']]; flat = [v for t in PG for v in (ord(t[0]),) + tuple(t[1:]) + (0,) * (4 - len(t))]; out = ctypes.create_string_buffer(7 * 2 * 84 * 24)
    r = FAST.centre(len(PG), (ctypes.c_int64 * len(flat))(*flat), (ctypes.c_int32 * 7)(*OU), q['cd'], b(q['pc'] + q['h']), b(v for x in q['x0'] for v in x), b(v for r in q['y0'] for y in r for v in y), out)
    if r == 1: return None
    assert r == 0, 'centre.c answers %d' % r; M = T.monos(q['cd']); o = out.raw; f = lambda k: {m: int.from_bytes(o[24 * (84 * k + i):24 * (84 * k + i) + 24], 'little', signed=True) for i, m in enumerate(M)}; return [(f(2 * j), f(2 * j + 1)) for j in range(7)]
def newton(q):
    """the seven centre polynomials (real part, imaginary part) from the start values by the Newton steps"""
    if q['kind'] not in ROW: ROW[q['kind']] = GP.rows(*NM[q['kind']])
    if FAST:
        C = fast(q)
        if C: return C
    n = max([q['cd'], q['yd']] + [int(k[1:]) for k in q['kits'][:2]]) + 1
    while len(KIT) < n: KIT.append(T.mk_kit(len(KIT), 64, 192))
    PG, OU = ROW[q['kind']]; X, _ = CC.newton(KIT[:n], 3, 7, q['cd'], q['yd'], list(q['pc']), list(q['h']), [tuple(x) for x in q['x0']], [[tuple(y) for y in r] for r in q['y0']], [tuple(t) for t in PG], list(OU)); K = KIT[q['cd']]
    assert all(x[0].e == 0 and x[1].e == 0 for x in X); return [(T.digits(K, x[0]), T.digits(K, x[1])) for x in X]
