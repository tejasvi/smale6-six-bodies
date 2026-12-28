"""second file of a box, third form (KSL3.LayPt7M1), called as layK_emit_v2"""
import sys, re, math, importlib.util, os
from fractions import Fraction as F
getattr(sys, 'set_int_max_str_digits', lambda n: None)(0); sys.dont_write_bytecode = True
KIT, KSRC, OUTD, NSP, TABLE, SRCDIR = sys.argv[1:7]; NAMES = sys.argv[7:]
NZL = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'nz_layK_v1.py'); PROGLAYLEAN = KSRC + '/ProgLayKV1.lean'; PTLEAN = KSRC + '/LayPt7M1.lean'; PTNAME = 'lay_point7M'; PTMOD = 'KSL3.LayPt7M1'
sys.path.insert(0, KIT)
import pk2_xg_twin_v2 as XT, pk2_mixtm5_twin_v1 as MT, chart_program as G, pk2_exact_v1 as X
from root import root, size, times, inverse

sp = importlib.util.spec_from_file_location('nzl', NZL); RL = importlib.util.module_from_spec(sp); sp.loader.exec_module(RL); S = 64; LR = 10
P = G.Prog(); _x = [G.Reg(P, P.var(a)) for a in range(12)]; _p = [G.Reg(P, P.var(12 + b)) for b in range(3)]; NO = [r.i for r in RL.nz(_x, _p)]
BD = P.ins[15:]; assert G.wfB(15, BD)
_lt = open(PROGLAYLEAN).read()
_bl = re.search(r'def nzBody : List Ins := \[(.*?)\]\n', _lt, re.S).group(1); _ol = re.search(r'def nzOut : List ℕ := \[(.*?)\]', _lt, re.S).group(1)
assert ' '.join(_bl.split()) == ' '.join(', '.join(G.ins_lean(t) for t in BD).split()) and [int(v) for v in _ol.split(',')] == NO, 'PROGRAM DIFFERS FROM ' + PROGLAYLEAN
assert len(NO) == 20
inp = lambda a: 27 + a if a < 12 else a - 12
QP = G.varsP(27) + [('add', 3 + j, 15 + j) for j in range(12)] + [G.relocIns(15, 39, inp, t) for t in BD]; RI = [G.rmap(15, 39, inp, o) for o in NO]
KR = MT.mk_kit(LR, S, 192); IR = XT.MixI(KR); OR = XT.XOpsG(IR, 10)
T64 = 2 ** 64; E40 = F(1, 2 ** 40)

def parse_box(path):
    txt = open(path).read()
    name = re.search(r'namespace PK2\.(\w+)', txt).group(1)
    wd = int(re.search(r'def wd : ℕ := (\d+)', txt).group(1))
    ts = [tuple(map(int, m)) for m in re.findall(r'\((\d+), (\d+), (\d+)\)', re.search(r'def ts6 : List \(ℕ × ℕ × ℕ\) := \[(.*?)\]\n', txt, re.S).group(1))]
    radN = [int(x) for x in re.search(r'def radN : List ℕ := \[(.*?)\]', txt, re.S).group(1).split(',')]
    pc = re.search(r'def pcs : List \(List \(\(ℕ × ℕ × ℕ\) × ℤ\)\) := (\[\[.*?\]\])\n', txt, re.S).group(1)
    ents = re.findall(r'\(\((\d+), (\d+), (\d+)\), \(?(-?\d+)\)?\)', pc); co = [int(e[3]) for e in ents]
    cs = re.search(r'def cenSt : List \(List \(ℕ × ℕ\)\) := \[(.*?)\]\n', txt, re.S).group(1)
    cen = [(int(a), int(b)) for a, b in re.findall(r'\[\((\d+), (\d+)\)\]', cs)]
    assert len(radN) == 24 and len(co) == 6
    return dict(name=name, wd=wd, ts=ts, radN=radN, pcs=co, cen=cen)

def discsL(b):
    p = b['pcs']; WD = b['wd']; ts = b['ts']; rad = b['radN']; pcs = [[((0, 0, 0), p[0]), ((1, 0, 0), p[1])], [((0, 0, 0), p[2]), ((0, 1, 0), p[3])], [((0, 0, 0), p[4]), ((0, 0, 1), p[5])]]
    env = [XT.gparX(KR, c) for c in pcs] + [XT.gdataX(KR, WD, ts, []) for _ in range(12)] + [XT.gwiden(XT.gdataX(KR, WD, ts, [b['cen'][l]]), rad[l] + rad[12 + l]) for l in range(12)]
    regs = X.tvalues(OR, env, QP); o = []
    for i in RI:
        m = X.tget(OR, regs, i); r, c = (MT.c0(KR, m.cs[0][0]), MT.c0(KR, m.cs[0][1])) if m.cs else (0, 0); o.append((r, c, int(XT.gmagN(IR, XT.gsub(IR, m, XT.gcstD(IR, r, c, S))))))
    return o

def parse_kl(name):
    for ns in ('KL5', 'KL4'):
        f = os.path.join(KLSRC, ns, name + '.lean')
        if os.path.exists(f): break
    else: raise Exception('no T1 module for %s' % name)
    t = open(f).read()
    cs = [tuple(int(v) for v in m) for m in re.findall(r'\(\((-?\d+)\), \((-?\d+)\), 64, (\d+)\)', re.search(r'def cs : List \(ℤ × ℤ × ℕ × ℕ\) := \[(.*?)\]\n', t, re.S).group(1))]
    m1 = re.search(r'V2\.pbo1 y\.1 0 ≤ \(\((-?\d+) / (\d+) : ℚ\) : ℝ\) \* V2\.pbo1 y\.1 2 \^ 3 \* V2\.pbo1 y\.1 1 \^ 4 → T1P y', t)
    m0 = re.search(r'\(\((-?\d+) / (\d+) : ℚ\) : ℝ\) \* V2\.pbo1 y\.1 2 \^ 3 \* V2\.pbo1 y\.1 1 \^ 4 ≤ V2\.pbo1 y\.1 0 → T1P y', t)
    lab = re.search(r'label ([0-9+\-]+)\)', t)
    assert len(cs) == 12
    return ns, cs, F(int(m1.group(1)), int(m1.group(2))), F(int(m0.group(1)), int(m0.group(2))), (lab.group(1) if lab else '?')

def rup(q, k=50):
    q = F(q)
    if q <= 0: return F(0)
    return F(math.isqrt((q.numerator << (2 * k)) // q.denominator) + 1, 2 ** k)

def rdn(q, k=50):
    q = F(q)
    if q <= 0: return F(0)
    return F(math.isqrt((q.numerator << (2 * k)) // q.denominator), 2 ** k)

def dn(q, k=50): q = F(q); return F(math.floor(q * 2 ** k), 2 ** k)
def upq(q, k=50): q = F(q); return F(math.floor(q * 2 ** k) + 1, 2 ** k)

def bump_up(q, bits=44):
    q = F(q)
    if q == 0: return F(1, 2 ** 90)
    a = abs(q); e = a.numerator.bit_length() - a.denominator.bit_length(); k = bits - e
    if k >= 0: return F(math.floor(q * 2 ** k) + 1, 2 ** k)
    s = 2 ** (-k); return F((math.floor(q / s) + 1) * s)

def bump_dn(q, bits=44): return -bump_up(-F(q), bits)

def sqrt_up(q, bits=44):
    q = F(q)
    if q <= 0: return F(1, 2 ** 90)
    e = (q.numerator.bit_length() - q.denominator.bit_length()) // 2; k = bits - e
    if k >= 0: return F(math.isqrt(math.floor(q * 4 ** k)) + 1, 2 ** k)
    s = 2 ** (-k); return F((math.isqrt(math.floor(q / (s * s))) + 1) * s)

def sqrt_dn(q, bits=44):
    q = F(q)
    if q <= 0: return None
    e = (q.numerator.bit_length() - q.denominator.bit_length()) // 2; k = bits - e
    if k >= 0: return F(math.isqrt(math.floor(q * 4 ** k)) - 1, 2 ** k)
    s = 2 ** (-k); return F((math.isqrt(math.floor(q / (s * s))) - 1) * s)

class D:
    def __init__(s, t): s.a, s.b, s.r = F(t[0], T64), F(t[1], T64), F(t[2], T64)
    def up(s): return rup(s.a ** 2 + s.b ** 2) + s.r + E40
    def lo(s): return rdn(s.a ** 2 + s.b ** 2) - s.r - E40
    def chk_up(s, m): return 0 <= m - s.r and s.a ** 2 + s.b ** 2 <= (m - s.r) ** 2
    def chk_lo(s, m): return 0 <= m + s.r and (m + s.r) ** 2 <= s.a ** 2 + s.b ** 2
    def dist(s, wa, wb): return s.r + rup((s.a - wa) ** 2 + (s.b - wb) ** 2) + E40
    def chk_dist(s, wa, wb, e): return 0 <= e - s.r and (s.a - wa) ** 2 + (s.b - wb) ** 2 <= (e - s.r) ** 2

class DS(D):
    def __init__(s, l, u, d): s.a, s.b, s.r = (l + u) / 2 * d.a, (l + u) / 2 * d.b, u * d.r + (u - l) / 2 * (abs(d.a) + abs(d.b))

def chartE_discs(K, box):
    lB, uB, b0, b1 = box['lB'], box['uB'], box['be0'], box['be1']
    s4 = lambda d: DS(b0 ** 4, b1 ** 4, d); s3 = lambda d: DS(b0 ** 3, b1 ** 3, d); s7 = lambda d: DS(b0 ** 7, b1 ** 7, d); sB = lambda d: DS(lB, uB, d); sB3 = lambda d: DS(lB ** 3, uB ** 3, d)
    Ds = {0: s7(K[0]), 1: s4(K[1]), 2: s4(K[2]), 6: s4(K[3]), 7: s4(K[4]), 8: s4(K[5]), 9: K[11], 10: sB(K[6]), 11: s4(K[13])}
    DL = {0: K[7], 1: sB3(K[8]), 2: sB3(K[9]), 3: s4(K[12]), 4: sB(K[14]), 5: s4(K[16]), 6: s3(K[17]), 7: s3(K[18]), 8: K[19], 9: sB(K[15]), 10: K[10]}
    return Ds, DL

def sep(d1, d2): return rdn((d1.a - d2.a) ** 2 + (d1.b - d2.b) ** 2) - d1.r - d2.r - E40
def chk_sep(d1, d2, de): s = de + d1.r + d2.r; return 0 <= s and s ** 2 <= (d1.a - d2.a) ** 2 + (d1.b - d2.b) ** 2

def parse_stmt(path, name):
    t = open(path).read()
    i = t.index('theorem %s ' % name); j = t.index(':= by', i)
    s = re.sub(r'--[^\n]*', '', t[i + len('theorem %s ' % name): j])
    groups = []; k = 0
    while k < len(s):
        c = s[k]
        if c in '({':
            depth = 0; m = k
            while True:
                if s[m] in '({[': depth += 1
                elif s[m] in ')}]': depth -= 1
                if depth == 0: break
                m += 1
            groups.append((c, s[k + 1:m])); k = m + 1
        elif c == ':': break
        else: k += 1
    out = []
    for c, body in groups:
        d = 0; pos = None
        for q, ch in enumerate(body):
            if ch in '({[': d += 1
            elif ch in ')}]': d -= 1
            elif ch == ':' and d == 0 and body[q - 1] == ' ' and q + 1 < len(body) and body[q + 1] == ' ': pos = q; break
        out.append((c, body[:pos].split(), ' '.join(body[pos + 1:].split())))
    return out

def tokenize(s):
    toks = []; i = 0
    while i < len(s):
        if s[i].isspace(): i += 1; continue
        m = re.match(r'\d+', s[i:])
        if m: toks.append(('num', int(m.group()))); i += m.end(); continue
        m = re.match(r"[^\W\d][\w'.]*", s[i:])
        if m: toks.append(('id', m.group())); i += m.end(); continue
        for op in ('≤', '<', '+', '-', '*', '/', '^', '(', ')', ':', '‖', ',', '⁻¹', '='):
            if s.startswith(op, i): toks.append(('op', op)); i += len(op); break
        else: raise ValueError('bad char %r' % s[i])
    return toks

class Parser:
    def __init__(s, toks): s.t = toks; s.i = 0
    def peek(s): return s.t[s.i] if s.i < len(s.t) else (None, None)
    def eat(s, v=None):
        tk = s.t[s.i]
        if v is not None and tk[1] != v: raise ValueError('expected %s got %s' % (v, tk))
        s.i += 1; return tk
    def rel(s):
        a = s.sum(); op = s.eat()[1]
        if op not in ('≤', '<'): raise ValueError('relation %s' % op)
        b = s.sum()
        if s.i != len(s.t): raise ValueError('trailing tokens')
        return (a, op, b)
    def sum(s):
        a = s.prod()
        while s.peek()[1] in ('+', '-'):
            op = s.eat()[1]; b = s.prod(); a = ('add' if op == '+' else 'sub', a, b)
        return a
    def prod(s):
        a = s.unary()
        while s.peek()[1] in ('*', '/'):
            op = s.eat()[1]; b = s.unary(); a = ('mul' if op == '*' else 'div', a, b)
        return a
    def unary(s):
        if s.peek()[1] == '-': s.eat(); return ('neg', s.unary())
        return s.power()
    def power(s):
        a = s.app()
        if s.peek()[1] == '^': s.eat(); return ('pow', a, s.unary())
        return a
    def app(s):
        tk = s.peek()
        if tk in (('id', 'max'), ('id', 'min')): s.eat(); a = s.atom(); b = s.atom(); return (tk[1], a, b)
        return s.atom()
    def atom(s):
        tk = s.eat()
        if tk[0] == 'num': return ('num', F(tk[1]))
        if tk[0] == 'id': return ('var', tk[1])
        if tk[1] == '(':
            e = s.sum()
            if s.peek()[1] == ':': s.eat(); s.eat()
            s.eat(')'); return e
        raise ValueError('bad token %s' % (tk,))

def ev(e, V):
    k = e[0]
    if k == 'num': return e[1]
    if k == 'var': return V(e[1])
    if k == 'add': return ev(e[1], V) + ev(e[2], V)
    if k == 'sub': return ev(e[1], V) - ev(e[2], V)
    if k == 'mul': return ev(e[1], V) * ev(e[2], V)
    if k == 'div':
        d = ev(e[2], V)
        if d == 0: raise Fail('division by 0')
        return ev(e[1], V) / d
    if k == 'pow':
        n = ev(e[2], V); assert n.denominator == 1 and n >= 0; return ev(e[1], V) ** int(n)
    if k == 'neg': return -ev(e[1], V)
    if k == 'max': return max(ev(e[1], V), ev(e[2], V))
    if k == 'min': return min(ev(e[1], V), ev(e[2], V))
    raise ValueError(k)

def vars_of(e):
    if e[0] == 'var': return {e[1]}
    if e[0] == 'num': return set()
    r = set()
    for x in e[1:]:
        if isinstance(x, tuple): r |= vars_of(x)
    return r

def factors(e): return factors(e[1]) + factors(e[2]) if e[0] == 'mul' else [e]

def prod_of(fs):
    if not fs: return ('num', F(1))
    e = fs[0]
    for f in fs[1:]: e = ('mul', e, f)
    return e

def lead(e):
    fs = factors(e); f0 = fs[0]
    if f0[0] == 'var': return f0[1], 1, prod_of(fs[1:])
    if f0[0] == 'pow' and f0[1][0] == 'var' and f0[2] == ('num', F(2)): return f0[1][1], 2, prod_of(fs[1:])
    return None

class Fail(Exception): pass

BIND = parse_stmt(PTLEAN, PTNAME)
ORDER = []
for brk, names, typ in BIND:
    if brk == '{': continue
    for nm in names: ORDER.append((nm, typ))
DECL = {nm: i for i, (nm, typ) in enumerate(ORDER)}
POINT = {'p', 'b', 'o', 'y'}
RCONST = [nm for nm, typ in ORDER if typ == 'ℝ' and nm not in POINT]
CCONST = [nm for nm, typ in ORDER if typ == 'ℂ']
STRUCT = {'hρ': '(pos_of_D1 hD)', 'hz': 'hz', 'hρ1': 'hD', 'hpd': 'rfl', 'hbd': 'rfl', 'hod': 'rfl', 'hyd': 'rfl', 'hr0': 'r0', 'hr1': 'r1', 'hr2': 'r2',
          'hr4': 'r4', 'hP1': 'hP1', 'hP0': 'hP0'}
BOXH = {'ho0', 'ho1', 'hb1', 'hb0'}

MEM = {('L', 9): 'm3', ('L', 11): 'm5', ('L', 10): 'm10', ('L', 0): 'm0', ('L', 1): 'm1', ('L', 2): 'm2', ('L', 6): 'm6', ('L', 7): 'm7', ('L', 8): 'm8',
       ('Y', 0): 'l0', ('Y', 1): 'l1', ('Y', 2): 'l2', ('Y', 10): 'l10',
       ('Y', 3): 'n4', ('Y', 4): 'n6', ('Y', 5): 'n8', ('Y', 6): 'n9', ('Y', 7): 'n10', ('Y', 8): 'n11', ('Y', 9): 'n7'}
DH = {'h3l': ('lo', 'rkal', 'L', 9), 'h3u': ('up', 'rkau', 'L', 9), 'h4u': ('up', 'rbu', 'Y', 3), 'h5l': ('lo', 'rhl', 'L', 11), 'h5u': ('up', 'rhu', 'L', 11),
      'h6l': ('lo', 'sabl', 'Y', 4), 'h6u': ('up', 'sabu', 'Y', 4), 'h7l': ('lo', 'sahl', 'Y', 9), 'h7u': ('up', 'sahu', 'Y', 9), 'h8l': ('lo', 'sbhl', 'Y', 5),
      'h8u': ('up', 'sbhu', 'Y', 5), 'h9u': ('up', 'kabu', 'Y', 6), 'h10u': ('up', 'kahu', 'Y', 7), 'h11l': ('lo', 'kbhl', 'Y', 8), 'h11u': ('up', 'kbhu', 'Y', 8),
      'hep': ('d1', 'ep', 'Y', 0), 'hpl': ('lo', 'pacl', 'Y', 0), 'hpu': ('up', 'pacu', 'Y', 0), 'hFbl': ('lo', 'Fbl', 'Y', 1), 'hFbu': ('up', 'Fbu', 'Y', 1),
      'hFhu': ('up', 'Fhu', 'Y', 2), 'hsx': ('up', 'sxu', 'Y', 10), 'hBwl': ('lo', 'Bwl', 'L', 10), 'hBwu': ('up', 'Bwu', 'L', 10),
      'dn0': ('up', 'n0u', 'L', 0), 'dB1l': ('lo', 'Bl', 'L', 1), 'dB1u': ('up', 'Bu', 'L', 1), 'dH2': ('up', 'Hu', 'L', 2), 'dL6': ('lo', 'Lb', 'L', 6),
      'dB7': ('up', 'Bb', 'L', 7), 'dH8': ('up', 'Hb', 'L', 8), 'dsp': ('sep', 'dsep', 'L', 1),
      'h5k': ('up', 'rhk', 'K', 13), 'h7k': ('lo', 'sahk', 'K', 15), 'hsd': ('dist', 'sr', 'Y', 9), 'hkd': ('dist', 'kr', 'Y', 7), 'hrd': ('dist', 'rr', 'L', 9)}
CPXH = {'hnscl': ('lo', 'nscl', 'sc'), 'hnscu': ('up', 'nscu', 'sc'), 'hnkc': ('up', 'nkc', 'kc'), 'hnrcl': ('lo', 'nrcl', 'rc'), 'hnks': ('up', 'nks', 'ks'),
        'hncl': ('lo', 'ncl', 'Lc'), 'hncu': ('up', 'ncu', 'Lc')}
SPECIAL = {'hnirc', 'hnksrc', 'heks', 'hgks', 'hLc'}
MANUALC = {'P1', 'P0', 'o0', 'o1', 'b1', 'b0', 'K', 'rb', 'dl', 'rhoL'} | {v[1] for v in DH.values()} | {v[1] for v in CPXH.values()} | {'nirc', 'nksrc', 'eks', 'gks'}
for nm in MANUALC: assert nm in RCONST, 'not a real constant of %s: %s' % (PTNAME, nm)

HYPS = []
for nm, typ in ORDER:
    if typ in ('ℝ', 'ℂ') or nm in POINT: continue
    if nm in STRUCT: HYPS.append((nm, typ, 'struct', None)); continue
    if nm in BOXH: HYPS.append((nm, typ, 'box', None)); continue
    if nm in DH: HYPS.append((nm, typ, 'data', None)); continue
    if nm in CPXH: HYPS.append((nm, typ, 'cpx', None)); continue
    if nm in SPECIAL: HYPS.append((nm, typ, 'special', None)); continue
    e = Parser(tokenize(typ)).rel()
    bad = [v for v in vars_of(e) if v not in RCONST and v not in ('Lc.re', 'Lc.im')]
    if bad: raise SystemExit('UNKNOWN HYPOTHESIS FORM %s : %s (%s)' % (nm, typ, bad))
    HYPS.append((nm, typ, 'pure', e))
seen_h = {h[0] for h in HYPS} | set(STRUCT)
for h in list(DH) + list(CPXH) + list(SPECIAL) + list(BOXH): assert h in seen_h, 'hypothesis %s missing in %s' % (h, PTNAME)

AUTO = [c for c in RCONST if c not in MANUALC]
DIR = {}; DEFS = {c: [] for c in AUTO}
cand_all = []
for nm, typ, kind, e in HYPS:
    if kind != 'pure': continue
    lhs, op, rhs = e; cands = []
    if vars_of(lhs) and vars_of(rhs):
        L = lead(rhs)
        if L and L[0] in DEFS and L[0] not in vars_of(lhs) | vars_of(L[2]): cands.append((L[0], 'lo', L[1], L[2], lhs, op))
        L = lead(lhs)
        if L and L[0] in DEFS and L[0] not in vars_of(rhs) | vars_of(L[2]): cands.append((L[0], 'up', L[1], L[2], rhs, op))
    for c in cands:
        if c[0] not in DIR: DIR[c[0]] = c[1]
    ok = [c for c in cands if DIR[c[0]] == c[1]]
    if ok:
        c = max(ok, key=lambda c: DECL[c[0]]); DEFS[c[0]].append((nm,) + c[1:])
NODEF = [c for c in AUTO if not DEFS[c]]
if NODEF: raise SystemExit('NO DEFINING HYPOTHESIS FOR %s' % NODEF)

DEPS = {c: sorted({v for d in DEFS[c] for v in vars_of(d[3]) | vars_of(d[4])} & set(AUTO)) for c in AUTO}
_idx = {}; _low = {}; _st = []; _on = set(); GROUP = {}; _cnt = [0]

def _scc(v):
    _idx[v] = _low[v] = _cnt[0]; _cnt[0] += 1; _st.append(v); _on.add(v)
    for w in DEPS[v]:
        if w not in _idx: _scc(w); _low[v] = min(_low[v], _low[w])
        elif w in _on: _low[v] = min(_low[v], _idx[w])
    if _low[v] == _idx[v]:
        comp = []
        while True:
            w = _st.pop(); _on.discard(w); comp.append(w)
            if w == v: break
        if len(comp) > 1 or v in DEPS[v]:
            g = tuple(sorted(comp, key=lambda c: DECL[c]))
            for w in comp: GROUP[w] = g

sys.setrecursionlimit(100000)
for c in AUTO:
    if c not in _idx: _scc(c)
for g in set(GROUP.values()):
    for c in g:
        if DIR[c] != 'lo' or any(d[2] != 1 for d in DEFS[c]): raise SystemExit('CYCLE NOT LINEAR FROM BELOW: %s' % (g,))

def lE(c, h): return F(c - h, T64)
def uE(c, h): return F(c + h, T64)

def qlit(x): x = F(x); return '(%d / %d : ℚ)' % (x.numerator, x.denominator) if x.denominator != 1 else '(%d : ℚ)' % x.numerator
def rlit(x): return '(%s : ℝ)' % qlit(x)

def solve(Ds, DLs, box, P1, P0, K):

    co = box['pcs']
    vals = {}; busy = set(); cx = {}
    man = {}
    man['P1'] = lambda V: P1
    man['P0'] = lambda V: P0
    man['o0'] = lambda V: box['om0']
    man['o1'] = lambda V: box['om1']
    man['b1'] = lambda V: box['be1']
    man['b0'] = lambda V: box['be0']
    cx['o0src'] = 'box'
    man['K'] = lambda V: K
    def disc(w, i): return Ds[i] if w == 'L' else (box['DK'][i] if w == 'K' else DLs[i])
    for h, (kd, c, w, i) in DH.items():
        if kd == 'lo': man[c] = (lambda w, i: lambda V: disc(w, i).lo())(w, i)
        elif kd == 'up': man[c] = (lambda w, i: lambda V: disc(w, i).up())(w, i)
        elif kd == 'd1': man[c] = (lambda w, i: lambda V: disc(w, i).dist(F(1), F(0)))(w, i)
        elif kd == 'sep': man[c] = lambda V: sep(Ds[1], Ds[2])

    def ctr(d):
        a = F(round(d.a * 2 ** 48), 2 ** 48); b = F(round(d.b * 2 ** 48), 2 ** 48); return a, b, d.dist(a, b)
    cx['sc'] = ctr(DLs[9]); cx['kc'] = ctr(DLs[7]); cx['rc'] = ctr(Ds[9])
    man['sr'] = lambda V: cx['sc'][2]; man['kr'] = lambda V: cx['kc'][2]; man['rr'] = lambda V: cx['rc'][2]
    sa, sb = cx['sc'][:2]; ka, kb = cx['kc'][:2]; ra, rb_ = cx['rc'][:2]
    s = complex(float(sa), float(sb)); w = root(inverse(s)); kcsc = times(complex(float(ka), float(kb)), s)
    if size(-w - kcsc) < size(w - kcsc): w = -w
    qa = F(round(w.real * 2 ** 60), 2 ** 60); qb = F(round(w.imag * 2 ** 60), 2 ** 60); cx['ks'] = (qa, qb)
    man['nscl'] = lambda V: rdn(sa * sa + sb * sb) - E40
    man['nscu'] = lambda V: rup(sa * sa + sb * sb) + E40
    man['nkc'] = lambda V: rup(ka * ka + kb * kb) + E40
    man['nrcl'] = lambda V: rdn(ra * ra + rb_ * rb_) - E40
    man['nks'] = lambda V: rup(qa * qa + qb * qb) + E40
    man['nirc'] = lambda V: bump_up(1 / V('nrcl'))
    man['nksrc'] = lambda V: bump_up(V('nks') / V('nrcl'))
    n2 = sa * sa + sb * sb
    man['eks'] = lambda V: rup((sa / n2 - (qa * qa - qb * qb)) ** 2 + (-sb / n2 - 2 * qa * qb) ** 2) + E40
    man['gks'] = lambda V: rdn((ka * sa - kb * sb + qa) ** 2 + (ka * sb + kb * sa + qb) ** 2) - (V('nkc') * V('sr') + V('nscu') * V('kr') + V('kr') * V('sr')) - E40
    def Lc(V):
        if 'Lc' not in cx:
            m = V('mhl'); mu_ = V('mhu'); n = ra * ra + rb_ * rb_
            la = (m + mu_) / 2 * (qa * (ra / n) - qb * (-rb_ / n)); lb = (m + mu_) / 2 * (qa * (-rb_ / n) + qb * (ra / n)); cx['Lc'] = (la, lb)
        return cx['Lc']
    man['ncl'] = lambda V: rdn(Lc(V)[0] ** 2 + Lc(V)[1] ** 2) - E40
    man['ncu'] = lambda V: rup(Lc(V)[0] ** 2 + Lc(V)[1] ** 2) + E40

    def f_rb(V):
        Lb, Bb, Hb = V('Lb'), V('Bb'), V('Hb')
        if Lb <= 0: raise Fail('Lb <= 0')
        r = dn(F(2 * float(Lb) / (float(Bb) + math.sqrt(float(Bb) ** 2 + 4 * float(Hb) * float(Lb))) * (1 - 1e-6)))
        if not (r > 0 and Bb * r + Hb * r ** 2 < Lb): raise Fail('rb')
        return r
    man['rb'] = f_rb
    def f_dl(V):
        x = (V('dsep') - V('Ub')) / (3 * V('Hu') + V('Bu'))
        if x <= 0: raise Fail('dl: discs of outputs 1 and 2 not apart (dsep %.3g Ub %.3g)' % (V('dsep'), V('Ub')))
        return min(F(1), dn(x, 44))
    man['dl'] = f_dl
    def f_rhoL(V):
        Kv = V('K'); q = V('Bl') / (Kv * V('Hu'))
        u2 = q - (q + 1) * Kv * V('cW') * V('rkau') / V('Bwl')
        u3 = V('dl') * V('Bwl') / (Kv * V('c26') * V('rhu')) - V('dl') - 1
        u = min(q, u2, u3)
        if u <= 0: raise Fail('rhoL (Bl/(K Hu) %.3g, cL1 %.3g, cL2 %.3g)' % (q, u2, u3))
        return dn(u * (1 - F(1, 2 ** 30)), 44)
    man['rhoL'] = f_rhoL
    def group(g):

        ext = sorted({v for c in g for d in DEFS[c] for v in vars_of(d[3]) | vars_of(d[4])} - set(g) - {'Lc.re'})
        for v in ext: V(v)
        def f(x, exact):
            W = lambda n: x[n] if n in x else (Lc(V)[0] if n == 'Lc.re' else vals[n])
            out = {}
            for c in g:
                bs = []
                for (hn, d, k, R, other, op) in DEFS[c]:
                    r = ev(R, W); o = ev(other, W)
                    if r <= 0: raise Fail('%s: factor <= 0 in %s' % (c, hn))
                    bs.append(o / r)
                out[c] = max(bs) if exact else float(max(bs))
            return out
        x = {c: 0.0 for c in g}
        for it in range(2000):
            y = {c: F(v) for c, v in x.items()}; nx = f(y, False)
            if any(v > 1e30 for v in nx.values()): raise Fail('cycle %s diverges' % (g,))
            done = all(abs(nx[c] - x[c]) <= 1e-15 * max(1.0, abs(nx[c])) for c in g); x = nx
            if done: break
        else: raise Fail('cycle %s does not converge' % (g,))
        for sc in (1e-9, 1e-6, 1e-3):
            x0 = {c: bump_up(F(v) * (1 + F(sc)) + F(1, 2 ** 80)) for c, v in x.items()}
            for _ in range(4):
                fx = f(x0, True)
                if all(fx[c] <= x0[c] for c in g): break
                x0 = {c: max(x0[c], bump_up(fx[c])) for c in g}
            if all(fx[c] <= x0[c] for c in g): break
        else: raise Fail('cycle %s: no point above the fixed point' % (g,))
        x1 = x0
        for c in g: vals[c] = x1[c]
    def V(nm):
        if nm in vals: return vals[nm]
        if nm == 'Lc.re': return Lc(V)[0]
        if nm == 'Lc.im': return Lc(V)[1]
        if nm in GROUP:
            group(GROUP[nm]); return vals[nm]
        if nm in busy: raise Fail('cycle at %s' % nm)
        busy.add(nm)
        if nm in man: v = F(man[nm](V))
        elif nm in DEFS:
            bs = []
            for (hn, d, k, R, other, op) in DEFS[nm]:
                r = ev(R, V); o = ev(other, V)
                if r <= 0: raise Fail('%s: factor <= 0 in %s' % (nm, hn))
                bs.append(o / r)
            if DIR[nm] == 'lo':
                q = max(bs); v = bump_up(q) if k == 1 else sqrt_up(q)
            else:
                q = min(bs)
                if k == 1: v = bump_dn(q)
                else:
                    v = sqrt_dn(q) if q > 0 else (F(0) if q == 0 else None)
                    if v is None: raise Fail('%s: square root of %.3g' % (nm, float(q)))
        else: raise Fail('no value for %s' % nm)
        busy.discard(nm); vals[nm] = v; return v
    for c in RCONST: V(c)

    bad = []
    for nm, typ, kind, e in HYPS:
        if kind == 'pure':
            lhs, op, rhs = e; a = ev(lhs, V); b = ev(rhs, V)
            if not (a < b if op == '<' else a <= b): bad.append('%s (%.4g vs %.4g)' % (nm, float(a), float(b)))
        elif kind == 'data':
            kd, c, w, i = DH[nm]; d = disc(w, i); v = vals[c]
            ok = {'lo': lambda: d.chk_lo(v), 'up': lambda: d.chk_up(v), 'd1': lambda: d.chk_dist(F(1), F(0), v),
                  'sep': lambda: chk_sep(Ds[1], Ds[2], v), 'dist': lambda: d.chk_dist(*cx[{'sr': 'sc', 'kr': 'kc', 'rr': 'rc'}[c]][:2], v)}[kd]()
            if not ok: bad.append(nm)
        elif kind == 'cpx':
            kd, c, pt = CPXH[nm]; a, b = Lc(V) if pt == 'Lc' else cx[pt][:2]; v = vals[c]
            ok = (0 <= v and v * v <= a * a + b * b) if kd == 'lo' else (0 <= v and a * a + b * b <= v * v)
            if not ok: bad.append(nm)
        elif kind == 'box':
            ok = {'ho0': vals['o0'] == box['om0'], 'ho1': vals['o1'] == box['om1'], 'hb1': vals['b1'] == box['be1'], 'hb0': vals['b0'] == box['be0']}[nm]
            if not ok: bad.append(nm)
        elif kind == 'special':
            if nm == 'hnirc': ok = vals['nrcl'] > 0 and 1 <= vals['nirc'] * vals['nrcl']
            elif nm == 'hnksrc': ok = vals['nrcl'] > 0 and vals['nks'] <= vals['nksrc'] * vals['nrcl']
            elif nm == 'heks': ok = vals['eks'] >= 0 and (sa / n2 - (qa * qa - qb * qb)) ** 2 + (-sb / n2 - 2 * qa * qb) ** 2 <= vals['eks'] ** 2
            elif nm == 'hgks':
                pr = vals['nkc'] * vals['sr'] + vals['nscu'] * vals['kr'] + vals['kr'] * vals['sr']; g = vals['gks']
                ok = 0 <= g + pr and (g + pr) ** 2 <= (ka * sa - kb * sb + qa) ** 2 + (ka * sb + kb * sa + qb) ** 2
            else: ok = True
            if not ok: bad.append(nm)
    return vals, cx, bad

def hyp_term(nm, typ, kind, vals, cx):
    if kind == 'struct': return STRUCT[nm]
    if kind == 'box': return {'ho0': 'go0', 'ho1': 'go1', 'hb1': 'gb1', 'hb0': 'gb0'}[nm]
    if kind == 'data':
        kd, c, w, i = DH[nm]
        if nm == 'h5k': return '(ssk_up kbp k5 (Dsc.up_of (by decide +kernel) kd5))'
        if nm == 'h7k': return '(ssk_lo kbp k7 (Dsc.lo_of (by decide +kernel) kd7))'
        if kd == 'lo': return '(Dsc.lo_of (by decide +kernel) %s)' % MEM[(w, i)]
        if kd == 'up': return '(Dsc.up_of (by decide +kernel) %s)' % MEM[(w, i)]
        if kd == 'd1': return '(dsc_dist1 %s (by decide +kernel) (by decide +kernel))' % MEM[(w, i)]
        if kd == 'sep': return '(sepD_of (by decide +kernel) m1 m2)'
        if kd == 'dist': return '(dsc_dist %s (by decide +kernel) (by decide +kernel))' % MEM[(w, i)]
    if kind == 'cpx':
        kd, c, pt = CPXH[nm]; a, b = cx[pt][:2]
        return '(cpx_%s %s %s %s (by norm_num) (by norm_num))' % (kd, qlit(a), qlit(b), qlit(vals[c]))
    if kind == 'special':
        (sa, sb), (ka, kb), (ra, rb_), (qa, qb), (la, lb) = cx['sc'][:2], cx['kc'][:2], cx['rc'][:2], cx['ks'], cx['Lc']
        if nm == 'hnirc':
            return '(inv_norm_up (cpx_lo %s %s %s (by norm_num) (by norm_num)) (by norm_num) (by norm_num))' % (qlit(ra), qlit(rb_), qlit(vals['nrcl']))
        if nm == 'hnksrc':
            return ('(mul_inv_norm_up (cpx_up %s %s %s (by norm_num) (by norm_num)) (cpx_lo %s %s %s (by norm_num) (by norm_num)) (by norm_num) (by norm_num))'
                    % (qlit(qa), qlit(qb), qlit(vals['nks']), qlit(ra), qlit(rb_), qlit(vals['nrcl'])))
        if nm == 'heks': return '(cpx_inv_sub_sq %s %s %s %s %s (by norm_num) (by norm_num))' % (qlit(sa), qlit(sb), qlit(qa), qlit(qb), qlit(vals['eks']))
        if nm == 'hgks':
            return '(cpx_gks %s (by norm_num) (by norm_num))' % ' '.join(qlit(x) for x in (ka, kb, sa, sb, qa, qb, vals['gks'], vals['nkc'], vals['sr'], vals['nscu'], vals['kr']))
        if nm == 'hLc': return '(cpx_Lc5 %s (by norm_num) (by norm_num))' % ' '.join(qlit(x) for x in (vals['mhl'], vals['mhu'], qa, qb, ra, rb_, la, lb))
    if kind == 'pure':
        if 'Lc.' in typ: return '(by simp only [cpx_re, cpx_im]; norm_num [max_def, min_def])'
        if 'max' in typ: return '(by norm_num [max_def, min_def])'
        return '(by norm_num)'
    raise ValueError(nm)

def args_text(vals, cx):
    out = []
    for nm, typ in ORDER:
        if nm in POINT: out.append('_')
        elif typ == 'ℝ': out.append(rlit(vals[nm]))
        elif typ == 'ℂ':
            a, b = {'sc': cx['sc'][:2], 'kc': cx['kc'][:2], 'rc': cx['rc'][:2], 'ks': cx['ks'], 'Lc': cx['Lc']}[nm]
            out.append('(cpx %s %s)' % (qlit(a), qlit(b)))
        else:
            kind = next(h[2] for h in HYPS if h[0] == nm) if nm not in STRUCT else 'struct'
            out.append(hyp_term(nm, typ, kind, vals, cx))
    lines = []; cur = '   '
    for a in out:
        if len(cur) + len(a) > 160: lines.append(cur); cur = '   '
        cur += ' ' + a
    lines.append(cur)
    return '\n'.join(lines)

KS = [F(11, 10), F(101, 100), F(6, 5), F(3, 2), F(2)]

def one(n, zero, c0, c1):
    box = parse_box('%s/PK2/%s.lean' % (SRCDIR, n)); p = box['pcs']
    lA, uA, lB, uB, lt, ut = lE(p[0], p[1]), uE(p[0], p[1]), lE(p[2], p[3]), uE(p[2], p[3]), lE(p[4], p[5]), uE(p[4], p[5])
    if lB <= 0 or lt < 0: return 'FAIL %s range' % n
    box.update(lB=lB, uB=uB, be0=dn(rdn(1 / uB), 40), be1=upq(rup(1 / lB), 40), om0=dn(rdn(max(F(0), lt * lB)), 40), om1=upq(rup(ut * uB), 40))
    be0, be1, om0, om1 = box['be0'], box['be1'], box['om0'], box['om1']
    assert 0 < be0 and be0 ** 2 * uB <= 1 and 1 <= be1 ** 2 * lB and 0 <= om0 and om0 ** 2 <= lt * lB and ut * uB <= om1 ** 2
    if om0 <= 0: return 'FAIL %s om not away from 0' % n
    ml = dn(1 - (be1 ** 6 * om1 ** 6 + F(1, 250) + om1 ** 4), 40)
    if ml <= 0: return 'FAIL %s mass' % n
    mu = upq(1 - (be0 ** 6 * om0 ** 6 + om0 ** 4), 40); P1 = dn(rdn(1 / (be1 ** 2 * c1 * mu)), 40); P0 = upq(rup(1 / (be0 ** 2 * c0 * ml)), 40)
    assert P1 > 0 and P1 ** 2 * (be1 ** 2 * c1 * mu) <= 1 and mu > 0 and 1 - (be0 ** 6 * om0 ** 6 + om0 ** 4) <= mu and 1 <= P0 ** 2 * (be0 ** 2 * c0 * ml)
    csK = discsL(box); K = [D(t) for t in csK]; box['DK'] = K; Ds, DLs = chartE_discs(K, box)
    best = None
    for Kv in KS:
        try: vals, cx, bad = solve(Ds, DLs, box, P1, P0, Kv)
        except Fail as ex: bad = ['FAIL ' + str(ex)]; vals = cx = None
        if not bad:
            write_module(n, zero, box, csK, c0, c1, ml, mu, P1, P0, Kv, vals, cx)
            lhs, op, rhs = next(h[3] for h in HYPS if h[0] == 'hmain'); W = lambda v: vals[v]
            return 'OK %s %s L %s..%s P1 %.4f P0 %.4f K %s hmain %.3f' % (n, zero, c0, c1, float(P1), float(P0), Kv, float(ev(lhs, W) / ev(rhs, W)))
        if best is None or len(bad) < len(best[1]): best = (Kv, bad)
    return 'FAIL %s %s L %s..%s P1 %.4f P0 %.4f K %s: %s' % (n, zero, c0, c1, float(P1), float(P0), best[0], ' '.join(best[1])[:400])

def write_module(n, zero, box, csK, c0, c1, ml, mu, P1, P0, Kv, vals, cx):
    p = box['pcs']; q = rlit; f = qlit; be0, be1, om0, om1 = box['be0'], box['be1'], box['om0'], box['om1']
    os.makedirs(OUTD, exist_ok=True)
    open('%s/%s.lean' % (OUTD, n), 'w').write(f"""import KSL3.LayBoxK1
import KSL3.LayRegK2
import KSL3.LayBoxK2
import KSL3.LayPt7M1
import EKL8.PKT0.SgdV1
import PK2.{n}

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # KSL3K.{NSP}.{n} (kStripK1, l3/py/layK_emit_v5.py after escKleaf6's ekl6_l323_layer_emit_v1.py and escKprod3B's box form): THE LAYER on the chart K' piece
`PK2.{n}` (type 1, third sign -, zero {zero}): `EKL1.QA`, hence `EKL1.LeafQ`, at every `Z10` zero of the piece with `{c0} m3 <= m1^2 <= {c1} m3`, `250 <= m3` (`m0 = 1`), by
`KSL3.LayPt7M1.lay_point7M` at each point ({P1} om^3 be^4 <= p <= {P0} om^3 be^4, K = {Kv}). Standard axioms only. -/

noncomputable section

namespace KSL3K.{NSP}.{n}

open PK2 PK2.RG MixTM5 MixTMS MixTMKitsW192 PK2.{n} EKP1 EKX1 EKX1.PK NKTube NKTube.DC10 GBC127A1.TP Q012T1 EKP3B.QuadBox EKP3B.QuadBox3b EKP3B.QuadBoxE3 EKL6.L323
open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill

def T : PTube1 := ⟨K10, K10_lok, wd, ts6, tsY, pcs, parSt, lamSt, cenSt, radN, 12, KPT0RowsV1.body, KPT0RowsV1.outB, 0⟩

theorem boxOK : EKX1.PK.BoxOK T where
  ok := ⟨by decide +kernel, by decide +kernel, by decide +kernel, KPT0RowsV1.hwf, fun q => tube q⟩
  hN := rfl
  hb := rfl
  ho := rfl
  hB := by decide +kernel
  hcen1 := by decide +kernel
  hsgd := EKL8.PKT0.hsgd_of T rfl rfl (by decide +kernel)

def csK : List (ℤ × ℤ × ℕ × ℕ) := [{', '.join('((%d), (%d), 64, %d)' % z for z in csK)}]
def dscK (i : ℕ) : Dsc := Dsc.ofK 64 (csK.getD i (0, 0, 0, 0))

theorem qok : ProgOK (buildProg1 12 ProgLayK.nzBody) := progOK_of_b _ (by decide +kernel)
theorem hk3 : pcs.length + parSt.length + lamSt.length = 12 + 3 := by decide +kernel
theorem hpc : ∀ i < pcs.length, inMF K10 (pcs.getD i []) = true := by decide +kernel
theorem dtest : discTestS K10 K10_lok wd ts6 tsY pcs parSt lamSt cenSt radN 12 ProgLayK.nzBody ProgLayK.nzOut 10 20 csK = true := by decide +kernel

theorem hdK : ∀ (q : ℕ → ℝ) (y : ℕ → ℂ), T.box q y → ∀ i < 20,
    (dscK i).Mem (chartRow T.N ProgLayK.nzBody ProgLayK.nzOut (Xv1 T.N (T.env q y)) (T.env q y) i) :=
  fun q y hy i hi => Dsc.mem_ofK (tube_disc1 K10 K10_lok wd ts6 tsY pcs parSt lamSt cenSt radN 12 KPT0RowsV1.body KPT0RowsV1.outB ProgLayK.nzBody
    ProgLayK.nzOut hpc hk3 10 20 ProgLayK.hwf ProgLayK.hout qok csK dtest q y hy i hi)

theorem rng : rngK ({p[2]}) ({p[3]}) ({p[4]}) ({p[5]}) {f(be0)} {f(be1)} {f(om0)} {f(om1)} = true := by decide +kernel

/-- **the layer on the piece** -/
theorem qA : ∀ y ∈ Reg psi1 abt1 T, Z10 y.1 y.2 → {q(c0)} * y.1 2 ≤ y.1 0 ^ 2 → y.1 0 ^ 2 ≤ {q(c1)} * y.1 2 → 250 ≤ y.1 2 → EKL1.QA y := by
  rintro ⟨ρ, u⟩ hy hz h0 h1 h250
  have G := lay_pt_factsK T boxOK rfl rfl (by decide) (by decide) dscK {f(be0)} {f(be1)} {f(om0)} {f(om1)} rng hdK hy hz
  dsimp only at G
  obtain ⟨hD, gb0, gb1, go0, go1, r0, r1, r2, r4, ⟨m3, m5, m10, m0, m1, m2, m6, m7, m8⟩, ⟨n4, n6, n8, n9, n10, n11, n7⟩, ⟨l0, l1, l2, l10⟩⟩ := G
  obtain ⟨kbp, z5, z7, k5, kd5, k7, kd7⟩ := lay_pt_factsK2 T boxOK rfl rfl (by decide) (by decide) dscK {f(be0)} {f(be1)} {f(om0)} {f(om1)} rng hdK hy hz
  obtain ⟨hP1, hP0⟩ := lay_P_of_L5 (pos_of_D1 hD) hz hD {q(be0)} {q(be1)} {q(om0)} {q(om1)} {q(c0)} {q(c1)} {q(P1)} {q(P0)} {q(ml)} {q(mu)}
    gb0 gb1 go0 go1 h250 h0 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact {PTNAME}
{args_text(vals, cx)}

theorem leafQ : ∀ y ∈ Reg psi1 abt1 T, Z10 y.1 y.2 → {q(c0)} * y.1 2 ≤ y.1 0 ^ 2 → y.1 0 ^ 2 ≤ {q(c1)} * y.1 2 → 250 ≤ y.1 2 → EKL1.LeafQ y :=
  fun y hy hz h0 h1 h250 => Or.inr (Or.inr (Or.inr (qA y hy hz h0 h1 h250)))

end KSL3K.{NSP}.{n}

#print axioms KSL3K.{NSP}.{n}.leafQ
""")

TAB = [l.split() for l in open(TABLE) if l.strip() and l[0] != '#']
for n, zero, c0, c1 in TAB:
    if NAMES and n not in NAMES: continue
    try: r = one(n, zero, F(c0), F(c1))
    except Exception as ex: r = 'ERROR %s %s' % (n, repr(ex)[:400])
    print(r, flush=True)
