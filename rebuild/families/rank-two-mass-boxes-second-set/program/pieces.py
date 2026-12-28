#!/usr/bin/env python3
"""pieces.py CLASS TILES OUT NAME REGION: the statement about one region of masses for one class, put together out of boxes.

REGION: atoms mu<j><op><fraction> with commas between them, for instance "mu1>1/8,mu2>1/2". The masses are sorted, 0 < mu0 <= mu1 <= mu2 <= 1.
TILES: lines  KIND name l0 u0 l1 u1 l2 u2 theorem module  with TAB between the fields:
    C96   closed box      l <= 2^96 mu <= u
    H64   half open box   l <  2^64 mu <= u
The region is cut by a tree of real cuts that are strict on one side,
    cut_lt j x : mu j <= x  |  x < mu j          cut_gt j x : mu j < x  |  x <= mu j
so that closed and half open boxes meet on their faces without loss. The tree is the smallest one whose cuts lie at ends of boxes (a search
with a memory over the sorted points of a node). Writes OUT/<package>/C/NAME.lean with `theorem final : DirectMassL CLASS (fun mu => REGION)`."""
import sys, os, json
from fractions import Fraction as Fr
CL = int(sys.argv[1]); TF = sys.argv[2]; OUT = sys.argv[3]; NAME = sys.argv[4]; REG = sys.argv[5]
PK = os.environ.get('PACKAGE', 'SH%02d') % CL
GAPS = os.environ.get('GAPS') == '1'
GEN = 'gen_class_v3.py'
MAXST = int(os.environ.get('MAXSTATES', '400000'))
sys.setrecursionlimit(100000)

tiles = []
for ln in open(TF):
    ln = ln.rstrip('\n')
    if not ln.strip() or ln.startswith('#'):
        continue
    r = ln.split('\t')
    if r[0] == 'cl':
        continue
    if r[0].isdigit():
        if int(r[0]) != CL:
            continue
        kind, name, E, thm, mod = 'C96', r[1], [int(x) for x in r[2:8]], '%s.E.%s.direct' % (PK, r[1]), '%s.E.%s' % (PK, r[1])
    else:
        kind, name, E = r[0], r[1], [int(x) for x in r[2:8]]
        assert kind in ('C96', 'H64', 'HC96', 'HH64'), ('kind', kind)
        thm = r[8] if len(r) > 8 and r[8] else None
        mod = r[9] if len(r) > 9 and r[9] else (thm.rsplit('.', 1)[0] if thm else None)
        assert thm or kind.startswith('H') and kind != 'H64', ('theorem missing', name)
    den = 2 ** 96 if kind.endswith('96') else 2 ** 64
    strict = kind.endswith('64')                      # half open below
    assert E[0] <= E[1] and E[2] <= E[3] and E[4] <= E[5], ('ends', name)
    lo = tuple((Fr(E[2 * j], den), strict) for j in range(3)); hi = tuple((Fr(E[2 * j + 1], den), False) for j in range(3))
    tiles.append(dict(kind=kind, name=name, E=E, lo=lo, hi=hi, thm=thm, mod=mod, hyp=kind.startswith('HC') or kind.startswith('HH')))
assert tiles, 'no tiles'

# ---------- region
atoms = []          # (j, op, value)
for a in REG.split(','):
    a = a.strip().replace(' ', '')
    assert a.startswith('mu') and a[2] in '012', ('atom', a)
    j = int(a[2]); rest = a[3:]
    for op in ('>=', '<=', '>', '<'):
        if rest.startswith(op):
            atoms.append((j, op, Fr(rest[len(op):]))); break
    else:
        raise SystemExit('bad atom %s' % a)


def tlo(a, b):      # tighter lower bound; bound = (value, strict) or None
    if a is None: return b
    if b is None: return a
    if a[0] != b[0]: return a if a[0] > b[0] else b
    return (a[0], a[1] or b[1])


def thi(a, b):
    if a is None: return b
    if b is None: return a
    if a[0] != b[0]: return a if a[0] < b[0] else b
    return (a[0], a[1] or b[1])


def eff(lo, hi):    # exact bounds of the sorted points 0 < mu0 <= mu1 <= mu2 <= 1 under raw bounds lo / hi
    L0 = tlo(lo[0], (Fr(0), True)); L1 = tlo(lo[1], L0); L2 = tlo(lo[2], L1)
    U2 = thi(hi[2], (Fr(1), False)); U1 = thi(hi[1], U2); U0 = thi(hi[0], U1)
    return (L0, L1, L2), (U0, U1, U2)


def is_empty(L, U):
    return any(L[j][0] > U[j][0] or (L[j][0] == U[j][0] and (L[j][1] or U[j][1])) for j in range(3))


def holds(t, L, U):
    for j in range(3):
        tl, tu = t['lo'][j], t['hi'][j]
        if not (L[j][0] > tl[0] or (L[j][0] == tl[0] and (not tl[1] or L[j][1]))): return False
        if not (U[j][0] < tu[0] or (U[j][0] == tu[0] and (not tu[1] or U[j][1]))): return False
    return True


lo0 = [None] * 3; hi0 = [None] * 3
for j, op, v in atoms:
    if op[0] == '>': lo0[j] = tlo(lo0[j], (v, op == '>'))
    else: hi0[j] = thi(hi0[j], (v, op == '<'))
ROOT = eff(lo0, hi0)
VALS = [sorted({t['lo'][j][0] for t in tiles} | {t['hi'][j][0] for t in tiles}) for j in range(3)]


def children(key, j, x, typ):
    L, U = list(key[0]), list(key[1])
    if typ == 'lt':     # mu j <= x | x < mu j
        a = (tuple(L), tuple(U[:j] + [thi(U[j], (x, False))] + U[j + 1:])); b = (tuple(L[:j] + [tlo(L[j], (x, True))] + L[j + 1:]), tuple(U))
    else:               # mu j < x | x <= mu j
        a = (tuple(L), tuple(U[:j] + [thi(U[j], (x, True))] + U[j + 1:])); b = (tuple(L[:j] + [tlo(L[j], (x, False))] + L[j + 1:]), tuple(U))
    return eff(*a), eff(*b)


memo = {}; nst = [0]


def term_of(key):   # terminal? -> ('empty',) / ('tile', i) / None
    L, U = key
    if is_empty(L, U): return ('empty',)
    for i, t in enumerate(tiles):
        if holds(t, L, U): return ('tile', i)
    return None


def cuts(key):
    L, U = key
    for j in (2, 1, 0):
        for x in VALS[j]:
            if L[j][0] <= x <= U[j][0]:
                for typ in ('lt', 'gt'):
                    a, b = children(key, j, x, typ)
                    if a != key and b != key:
                        yield j, x, typ, a, b


class TooMany(Exception):
    pass


def best(key):      # exact: smallest number of leaves
    if key in memo: return memo[key][0]
    nst[0] += 1
    if nst[0] > MAXST: raise TooMany()
    tt = term_of(key)
    if tt: memo[key] = (1, tt); return 1
    bc, bv = None, None
    for j, x, typ, a, b in cuts(key):
        c = best(a)
        if bv is not None and c >= bv: continue
        c += best(b)
        if bv is None or c < bv: bv, bc = c, (j, x, typ, a, b)
    if bc is None:
        memo[key] = (1, ('gap',)); return 1
    memo[key] = (bv, ('cut',) + bc); return bv


def greedy(key, depth=0):
    if key in memo: return
    assert depth < 200
    tt = term_of(key)
    if tt: memo[key] = (1, tt); return
    sc = None
    for j, x, typ, a, b in cuts(key):
        s = (term_of(a) is not None) + (term_of(b) is not None)
        if sc is None or s > sc[0]: sc = (s, (j, x, typ, a, b))
    if sc is None:
        memo[key] = (1, ('gap',)); return
    j, x, typ, a, b = sc[1]; greedy(a, depth + 1); greedy(b, depth + 1); memo[key] = (memo[a][0] + memo[b][0], ('cut', j, x, typ, a, b))


mode = 'exact'
try:
    best(ROOT)
except TooMany:
    memo.clear(); mode = 'greedy'; greedy(ROOT)


def fmtb(L, U):
    s = []
    for j in range(3):
        s.append('%s%s mu%d %s%s' % (L[j][0], ' <' if L[j][1] else ' <=', j, '< ' if U[j][1] else '<= ', U[j][0]))
    return ', '.join(s)


gaps = []; cnt = {'cut': 0, 'tile': 0, 'empty': 0}; used = {}


def walk(key):
    n = memo[key][1]
    if n[0] == 'cut':
        cnt['cut'] += 1; walk(n[4]); walk(n[5])
    elif n[0] == 'gap':
        gaps.append(fmtb(*key))
    else:
        cnt[n[0]] += 1
        if n[0] == 'tile': used.setdefault(n[1], len(used))


walk(ROOT)
if gaps:
    print(json.dumps({'module': None, 'gaps': len(gaps), 'mode': mode, 'states': nst[0], **cnt}))
    for g in gaps: print('GAP', g)
    raise SystemExit(0 if GAPS else 2)

# ---------- Lean
fr = lambda x: '(%d / %d : ℝ)' % (x.numerator, x.denominator) if x.denominator != 1 else '(%d : ℝ)' % x.numerator
pl = lambda x: '%d / %d' % (x.numerator, x.denominator) if x.denominator != 1 else '%d' % x.numerator
OPS = {'>=': lambda j, v: '%s ≤ μ %d' % (pl(v), j), '>': lambda j, v: '%s < μ %d' % (pl(v), j),
       '<=': lambda j, v: 'μ %d ≤ %s' % (j, pl(v)), '<': lambda j, v: 'μ %d < %s' % (j, pl(v))}
S0 = 'fun μ : Fin 3 → ℝ => ' + ' ∧ '.join(OPS[op](j, v) for j, op, v in atoms)
NS0 = len(atoms)
order = sorted(used, key=lambda i: used[i])
need_tile = any(tiles[i]['kind'].endswith('64') for i in order)


def ttype(t):
    E = t['E']
    if t['kind'].endswith('96'):
        return 'TBox (2 ^ 96) ![%d, %d, %d] ![%d, %d, %d]' % (E[0], E[2], E[4], E[1], E[3], E[5])
    return 'ScWalk.V2.Tile %s' % ' '.join(map(str, E))


ref = {}
hyps = []
defs = []
for k, i in enumerate(order):
    t = tiles[i]
    if t['hyp']:
        ref[i] = 'ht%d' % k; hyps.append('\n    (ht%d : DirectMassL %d (%s))' % (k, CL, ttype(t)))
    else:
        ref[i] = 't%d' % k
        if t['kind'] == 'C96':
            defs.append('/-- tile %s (closed, unit 2^-96) -/\ntheorem t%d : DirectMassL %d (%s) := DTK.tile %s' % (t['name'], k, CL, ttype(t), t['thm']))
        else:
            defs.append('/-- tile %s (half open, unit 2^-64) -/\ntheorem t%d : DirectMassL %d (%s) :=\n  fun d hN hmo _ hT c a b σ ζ hch hs => %s d hN hmo hT c a b σ ζ hch hs' % (
                t['name'], k, CL, ttype(t), t['thm']))
any_ref = ref[order[0]] if order else None


def pattern(depth):
    p = '⟨%s⟩' % ', '.join('hS%d' % (i + 1) for i in range(NS0)) if NS0 > 1 else 'hS1'
    for i in range(depth):
        p = '⟨%s, hc%d⟩' % (p, i)
    return p


def term(key, depth, ind):
    pad = '  ' * ind; n = memo[key][1]
    if n[0] == 'cut':
        j, x, typ, a, b = n[1:]
        return '%s(cut_%s %d %s\n%s\n%s)' % (pad, typ, j, fr(x), term(a, depth + 1, ind + 1), term(b, depth + 1, ind + 1))
    pat = pattern(depth)
    if n[0] == 'empty':
        return '%s(directMassL_sorted_mono (fun μ hC h0 h01 h12 h2 => by\n%s  obtain %s := hC\n%s  exfalso; linarith) %s)' % (pad, pad, pat, pad, any_ref)
    i = n[1]; t = tiles[i]
    if t['kind'].endswith('96'):
        return ('%s(directMassL_sorted_mono (fun μ hC h0 h01 h12 h2 j => by\n%s  obtain %s := hC\n%s  fin_cases j <;> refine ⟨?_, ?_⟩ <;> norm_num <;> linarith) %s)'
                % (pad, pad, pat, pad, ref[i]))
    return ('%s(directMassL_sorted_mono (fun μ hC h0 h01 h12 h2 => by\n%s  obtain %s := hC\n%s  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num <;> linarith) %s)'
            % (pad, pad, pat, pad, ref[i]))


m = '%s.C.%s' % (PK, NAME)
mods = []
for i in order:
    t = tiles[i]
    if not t['hyp'] and t['mod'] not in mods: mods.append(t['mod'])
s = ['import DTK.KitV1'] + (['import ScWalk.SndV3'] if need_tile else []) + ['import %s' % x for x in mods] + [
    '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '',
    '/-! # %s (2026-12-23; generated by %s): CLASS %d of the direct cover on the region' % (m, GEN, CL),
    '{%s}' % REG.replace(',', ', '),
    'from %d tiles (%d closed, %d half open; %d as named hypotheses) by a tree of real cuts, strict on one side (cut_lt / cut_gt below;' % (
        len(order), sum(tiles[i]['kind'].endswith('96') for i in order), sum(tiles[i]['kind'].endswith('64') for i in order), len(hyps)),
    '%d cuts, %d tile leaves through directMassL_sorted_mono, %d empty leaves; %s tree). -/' % (cnt['cut'], cnt['tile'], cnt['empty'], mode), '',
    'namespace %s' % m, '', 'open L2Trees1.DT L2Trees1.CS', '',
    '/-- One cut, strict above: `μ j ≤ x` or `x < μ j`. -/',
    'theorem cut_lt {cl : ℕ} {S : (Fin 3 → ℝ) → Prop} (j : Fin 3) (x : ℝ)',
    '    (hlo : DirectMassL cl (fun μ => S μ ∧ μ j ≤ x)) (hhi : DirectMassL cl (fun μ => S μ ∧ x < μ j)) : DirectMassL cl S :=',
    '  fun d hN hmo hr hS c a b σ ζ hch hs => (le_or_gt ((ZetaCL1.Leaf.muOf d.m4) j) x).elim',
    '    (fun h => hlo d hN hmo hr ⟨hS, h⟩ c a b σ ζ hch hs) (fun h => hhi d hN hmo hr ⟨hS, h⟩ c a b σ ζ hch hs)', '',
    '/-- One cut, strict below: `μ j < x` or `x ≤ μ j`. -/',
    'theorem cut_gt {cl : ℕ} {S : (Fin 3 → ℝ) → Prop} (j : Fin 3) (x : ℝ)',
    '    (hlo : DirectMassL cl (fun μ => S μ ∧ μ j < x)) (hhi : DirectMassL cl (fun μ => S μ ∧ x ≤ μ j)) : DirectMassL cl S :=',
    '  fun d hN hmo hr hS c a b σ ζ hch hs => (lt_or_ge ((ZetaCL1.Leaf.muOf d.m4) j) x).elim',
    '    (fun h => hlo d hN hmo hr ⟨hS, h⟩ c a b σ ζ hch hs) (fun h => hhi d hN hmo hr ⟨hS, h⟩ c a b σ ζ hch hs)', '']
s += defs + ([''] if defs else [])
s += ['/-- **Class %d on {%s}**: no rank-2 core of class %d with sorted masses in the region. -/' % (CL, REG.replace(',', ', '), CL),
      'theorem final%s : DirectMassL %d (%s) :=' % (''.join(hyps), CL, S0), term(ROOT, 0, 1), '', 'end %s' % m, '', '#print axioms %s.final' % m, '']
os.makedirs(os.path.join(OUT, PK, 'C'), exist_ok=True)
open(os.path.join(OUT, PK, 'C', NAME + '.lean'), 'w').write('\n'.join(s))
print(json.dumps({'module': m, 'mode': mode, 'states': nst[0], 'tiles_used': len(order), 'hyps': len(hyps), 'imports': mods, **cnt}))
