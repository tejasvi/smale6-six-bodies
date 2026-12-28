"""midlist.py : the list `midBL` of a file, computed from the numbers that stand beside it in the same file.
For every leaf the values `outsL` (or packed `outsBL`) and the box `bTL` go through the first part of a fixed program (data/steps-1.json or steps-2.json, 471 steps);
the values that the second part reads are packed into one whole number a leaf.  Whole numbers only."""
import re, json, os, ctypes
import leaf as M, taylor as T
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SC = T.SC; HALF = 604462909807314587353088; OMGN = 1046960471077192669696698
def tvars(t, acc):
    if isinstance(t, list) and t:
        if t[0] == 'var': acc.add(t[1])
        else:
            for u in t[1:]: tvars(u, acc)
    return acc
class Tail:
    def __init__(s, name):
        with open(HERE + '/data/' + name) as f: q = json.load(f)
        s.A, s.mid = q['steps'], q['kept']; s.vars = [tvars(st['x'], set()) if st['kind'] == 'ce' else {st['x']} for st in s.A]
    def mids(s, lits, c, h, margin):
        k = 3; X = M.Ctx(k, list(h[:3])); z0 = lambda: {p: 0 for p in T.pairs(k)}; env = {i: M.tcst(0, 0, k) for i in range(94)}
        def lit(a): c_, l, Q, e = a; return (c_, [l[i] if i < len(l) else 0 for i in range(k)], {p: (Q.get(p, 0) if p[0] < 2 and p[1] < 2 else 0) for p in T.pairs(k)}, e)
        for i, (a, b) in lits.items(): env[i] = (lit(a), lit(b))
        env[8] = ((c[2], [0, 0, SC], z0(), 0), T.tconst(0, k)); env[9] = ((-HALF, [0] * 3, z0(), 1), (OMGN, [0] * 3, z0(), 1)); env[10] = ((-HALF, [0] * 3, z0(), 1), (-OMGN, [0] * 3, z0(), 1))
        for st, vs in zip(s.A, s.vars):
            if any(env.get(v) is None for v in vs): env[st['slot']] = None
            elif st['kind'] == 'ce': env[st['slot']] = M.ceval(st['x'], env, X)
            elif st['kind'] == 'rcp': env[st['slot']] = M.crecip(env[st['x']], X)[0]
            else: env[st['slot']] = M.csqrtT(env[st['x']], X)
        return [(m, env[m]) for m in s.mid if env.get(m) is not None], margin
FAST = ctypes.CDLL(os.path.abspath(os.environ['LISTS'])) if os.environ.get('LISTS') else None
B64 = lambda l: b''.join(v.to_bytes(64, 'little', signed=True) for v in l)
def compiled(s, which):
    """the steps of s in the order in which the C program fast_lists.c takes them"""
    start, code, arg, rf, rd, cst = [0], [], [], [0], [], []
    def post(t):
        o = t[0]
        if o == 'var': code.append(0); arg.append(t[1])
        elif o in ('cst', 'icst'): code.append(1); arg.append(len(cst) // 2); cst.extend([0, SC] if o == 'icst' else [int(t[1]) * SC, 0] if len(t) == 2 else [int(t[1]), int(t[2])])
        else: [post(u) for u in t[1:]]; code.append({'neg': 2, 'conj': 3, 'add': 4, 'sub': 5, 'mul': 6}[o]); arg.append(0)
    for st, vs in zip(s.A, s.vars):
        if st['kind'] == 'ce': post(st['x'])
        else: code.append({'rcp': 8, 'sqrt': 9}[st['kind']]); arg.append(st['x'])
        code.append(7); arg.append(st['slot']); start.append(len(code)); rd.extend(sorted(vs)); rf.append(len(rd))
    a = lambda l: (ctypes.c_int32 * max(1, len(l)))(*l); assert FAST.program(which, len(s.A), len(code), len(rd), len(s.mid), len(cst), a(start), a(code), a(arg), a(rf), a(rd), a(s.mid), B64(cst)) == 64, 'size of the numbers in fast_lists.c'
    FAST.leaf.restype = ctypes.c_long; FAST.leaf.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p, ctypes.c_long]; return which
ROOM = ctypes.create_string_buffer(1 << 21) if FAST else None
def quick(s, lits, c, h, margin):
    """the packed number of a leaf in hexadecimal by the C program; None if a number is too large for it"""
    n = []
    for a, b in lits.values():
        for x in (a, b): n += [x[0], x[1][0], x[1][1], x[2][(0, 0)], x[2][(0, 1)], x[2][(1, 1)], x[3]]
    k = list(lits); r = FAST.leaf(s.which, len(k), (ctypes.c_int32 * max(1, len(k)))(*k), B64(n + [c[2]] + list(h[:3]) + [margin]), ROOM, len(ROOM))
    if r == -1: return None
    assert r > 0, 'fast_lists.c answers %d' % r; return ROOM.raw[:r].decode()
def zz(x): return 2 * x if x >= 0 else -2 * x - 1
def packed(md, margin):
    ds = []
    for _, L in md:
        for a in L: c, l, Q, e = a; ds += [zz(v) for v in (c, l[0], l[1], l[2], Q[(0, 0)], Q[(0, 1)], Q[(0, 2)], Q[(1, 1)], Q[(1, 2)], Q[(2, 2)], e + margin)]
    w = max([z.bit_length() for z in ds] + [1]) if ds else 0; B = 0
    for k, z in enumerate(ds): B |= z << (w * k)
    return B, w
I = lambda s: int(s.strip('() '))
TL = {}
def tail(t):
    n = 'steps-2.json' if 'MPC1.H3.' in t else 'steps-1.json'
    if n not in TL:
        TL[n] = Tail(n)
        if FAST: TL[n].which = compiled(TL[n], len(TL) - 1)
    return TL[n]
OUTS = re.compile(r'^(?:noncomputable )?def outsL : [^\n]*? := \[\n(.*?)\]\n', re.M | re.S); MID = re.compile(r'^((?:noncomputable )?def midBL : [^\n]*? := )(\[\[.*?\]\]|\[\]|@mid@)$', re.M | re.S); BTL = re.compile(r'^(?:noncomputable )?def bTL : [^\n]*? := \[(.*)\]$', re.M)
LIT = re.compile(r'\((\d+), \(\(tmLc 2 (\S+) \[(\S+), (\S+)\] \[(\S+), (\S+), (\S+)\] (\S+?)\),\s*\(tmLc 2 (\S+) \[(\S+), (\S+)\] \[(\S+), (\S+), (\S+)\] (\S+?)\)\)\)')
def leaves_of(s):
    o = []
    for x in re.split(r'\n  \[(?=\()', '\n' + s):
        if not x.strip(): continue
        L = {}
        for y in LIT.finditer(x): v = [I(q) for q in y.groups()[1:]]; f = lambda u: (u[0], [u[1], u[2]], {(0, 0): u[3], (0, 1): u[4], (1, 1): u[5]}, u[6]); L[int(y.group(1))] = (f(v[:7]), f(v[7:]))
        o.append(L)
    return o
OUTB = re.compile(r'^(?:noncomputable )?def outsBL : [^\n]*? := \[(.*)\]\n(?:noncomputable )?def outsWL : [^\n]*? := \[(.*)\]\n(?:noncomputable )?def outsS : [^\n]*? := \[(.*)\]$', re.M)
def leaves_of_packed(m):
    """the same values from the packed form: 14 digits for every slot"""
    o = []; S = [int(x) for x in m.group(3).split(',')]; un = lambda z: z // 2 if z % 2 == 0 else -(z + 1) // 2
    for b, w in zip(m.group(1).split(','), m.group(2).split(',')):
        b, w = int(b, 16), int(w); d = [un((b >> (w * k)) & ((1 << w) - 1)) for k in range(14 * len(S))]; f = lambda u: (u[0], [u[1], u[2]], {(0, 0): u[3], (0, 1): u[4], (1, 1): u[5]}, u[6]); o.append({s: (f(d[14 * j:14 * j + 7]), f(d[14 * j + 7:14 * j + 14])) for j, s in enumerate(S)})
    return o
def boxes_of(s): return [[([I(q) for q in u.split(',')], [I(q) for q in v.split(',')]) for u, v in re.findall(r'\(\[([^\]]*)\], \[([^\]]*)\]\)', r)] for r in re.findall(r'\[((?:\(\[[^\]]*\], \[[^\]]*\]\)(?:, )?)*)\]', s)]
WL = re.compile(r'^(?:noncomputable )?def midWL : [^\n]*? := \[(.*)\]$', re.M)
def lists(t):
    """for every definition of midBL: (start, end of its right side, the right side computed again out of the text before and beside it, or None)"""
    g = re.search(r'literal margin (\d+)', t); g = int(g.group(1)) if g else 1024; O = sorted([(m.end(), m, leaves_of) for m in OUTS.finditer(t)] + [(m.end(), m, leaves_of_packed) for m in OUTB.finditer(t)], key=lambda x: x[0]); o = []
    for m in MID.finditer(t):
        before = [x for x in O if x[0] <= m.start()]; r = None
        try:
            ue, u, how = before[-1]; b = list(BTL.finditer(t, ue, m.start()))[-1]; W = [[int(q) for q in x.split(',') if q.strip()] for x in re.findall(r'\[([^\[\]]*)\]', WL.search(t, m.end()).group(1))]; L, BT, rows = (how(u) if how is leaves_of_packed else how(u.group(1))), boxes_of(b.group(1)), []; assert len(L) == len(BT) == len(W), 'leaves %d boxes %d widths %d' % (len(L), len(BT), len(W))
            for i in range(len(L)):
                assert len(BT[i]) == len(W[i]); q = []
                for j, (c, h) in enumerate(BT[i]):
                    if W[i][j] == 0: q.append('0x0'); continue
                    q.append((quick(tail(t), L[i], c, h, g) if FAST else None) or '0x%x' % packed(*tail(t).mids(L[i], c, h, g))[0])
                rows.append(q)
            r = '[%s]' % ',\n  '.join('[' + ', '.join(q) + ']' for q in rows)
        except Exception as e: r = 'FAULT ' + repr(e)[:150]
        o.append((m.start(2), m.end(2), r))
    return o
def whole(s):
    """the text again out of the short form"""
    o, a = [], 0
    for x, y, r in lists(s):
        if s[x:y] == '@mid@': o += [s[a:x], r]; a = y
    return ''.join(o) + s[a:]
