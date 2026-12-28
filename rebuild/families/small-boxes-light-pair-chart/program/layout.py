"""layout.py: the Lean text of every module of the family, out of its numbers.
A lot = one box of the first cover (EKP3QK.<BOX>) with the smaller boxes that close its holes (EKP3QB.<box> tube, EKP3QN.<box> join, EKP3QN.<box>S<k> check modules).
The form of the text changed while the family was made; every module carries the number V of its form (11 .. 24)."""
import os
from fractions import Fraction as FR
HERE = os.path.dirname(os.path.abspath(__file__))
D_ = '(by decide +kernel)'; W1 = '(-1, -1, -1) (1, 1, 1)'
HD = 'set_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option exponentiation.threshold 8192\n\n'
OP0 = 'open MixHoTM.V0 MixHoTM.Sem PK2 PK2.RG EKP1 EKX1 EKX1.PK Q012T1 NKTube.DC10 GBC127A1.TP EKL6.T2P EKL6.T2B A1K.PointT2 A1K.QuadT2 A1K.BoxT2 A1K.K71T2 A1K.RectV1 A1K.BoxR A1K.Cut EKP3QL EKP3QA EKP3QT'
KITS = {'QT': '', 'QU': ' EKP3QU', 'QV': ' EKP3QU EKP3QV', 'QW': ' EKP3QU EKP3QV EKP3QW', 'QX': ' EKP3QU EKP3QV EKP3QW EKP3QX'}
IT = list(range(9)) + [21]
ab_ = lambda ab: ' '.join('(%d)' % v for v in ab)
z3 = lambda v: '(%s)' % ', '.join('%d' % x for x in v)
z_ = lambda v: '(%d)' % v if v < 0 else '%d' % v
imports = lambda *L: ''.join('import %s\n' % m for m in L)
def kit_imports(kit, fast): return imports('EKX1.PK2JoinV1', 'A1K.CutJoinV1', 'A1K.TransferV1', 'EKP3%s.SplitV1' % kit, 'EKP3QL.PcsV1', 'EKP3QL.RowsV1', *(['EKP3QZ.CopyV1'] if fast else []))
def opens(kit): return OP0 + KITS[kit]
# ---- numbers
def pol_text(M, R, i, d):
    """one output: its polynomial (real part, imaginary part, two errors); M[c][b][a], total degree <= d, no zeros at the end"""
    def cut(l, z):
        while l and l[-1] == z: l = l[:-1]
        return l
    ls = lambda P: '[%s]' % ', '.join('[%s]' % ', '.join('[%s]' % ', '.join('%d' % v for v in r) for r in q) for q in cut([cut([cut([int(P[c, b, a]) for a in range(d - b - c + 1)], 0) for b in range(d - c + 1)], []) for c in range(d + 1)], []))
    return '⟨%s,\n  %s, %d, %d⟩' % (ls(M[2 * i]), ls(M[2 * i + 1]), R[2 * i], R[2 * i + 1])
def pols_text(p, idx, n):
    A, R = p; d = A.shape[1] - 1; return '[%s]' % ',\n '.join(pol_text(A, R, i, d) if i in idx else '⟨[], [], 0, 0⟩' for i in range(n))
class Pols:
    """texts of the two lists of polynomials of a box"""
    def __init__(s, H, Q, full): s.h = pols_text(H, (0, 1, 2), 3); s.q = pols_text(Q, range(22) if full else IT, 22)
    def defs(s, k=''): return 'noncomputable def psH%s : List Pol := %s\n\nnoncomputable def ps%s : List Pol := %s\n\n' % (k, s.h, k, s.q)
# ---- heads
def head_check(full, V, what, base, z, lab, n, kit, words=''): return '/-! %s# %s (escKprod3, 2026-12-24, py/ql/ek3_ql_emitB_v%d.py; input 33b): %s of the kill `%s.kill` (zero %s, finished box PK2.KT2a1%sC%04d) -/\n\nnamespace %s\n\n%s\n\n' % (words, full, V, what, base, z, lab, n, base, opens(kit))
# ---- trees: ['sp', axis, m, lower, upper] with m in units 2^-E, or a leaf (kind, text)
def walk(t, nm, lo, hi, clo, chi, out):
    """pieces of a tree in the order of the text: (name, kind, node, corners as text, corners as triples)"""
    if t[0] != 'sp' or t[5]: out.append((nm, 'piece', t, lo, hi, clo, chi)); return
    a, m = t[1], '(%d)' % t[2]
    if a == 0: L, U = (lo, '(%s, %s.2)' % (m, hi)), ('(%s, %s.2)' % (m, lo), hi)
    elif a == 1: L, U = (lo, '(%s.1, %s, %s.2.2)' % (hi, m, hi)), ('(%s.1, %s, %s.2.2)' % (lo, m, lo), hi)
    else: L, U = (lo, '(%s.1, %s.2.1, %s)' % (hi, hi, m)), ('(%s.1, %s.2.1, %s)' % (lo, lo, m), hi)
    put = lambda c: tuple(m if i == a else v for i, v in enumerate(c))
    walk(t[3], nm + 'l', *L, clo, put(chi), out); walk(t[4], nm + 'u', *U, put(clo), chi, out); out.append((nm, 'node', t, lo, hi, clo, chi))
def tree_text(t): return (t[1] if isinstance(t[1], str) else t[1]()) if t[0] != 'sp' else '.sp %d %s (%s)\n (%s)' % (t[1], z_(t[2]), tree_text(t[3]), tree_text(t[4]))
class Tree:
    """the tree of one box, cut into pieces; one statement for every piece and every inner node"""
    def __init__(s, t, E, ab, full, rn, V):
        s.V, s.E, s.full = V, E, 'true' if full else 'false'; s.rn = rn; s.pp = ' '.join('(pr (%d) (%d) 0 (-1) 1)' % (ab[2 * i], ab[2 * i + 1]) for i in range(3)); s.L = []; a, b = '-2 ^ %d' % E, '2 ^ %d' % E
        walk(t, 'tr', '(%s, %s, %s)' % (a, a, a), '(%s, %s, %s)' % (b, b, b), (a, a, a), (b, b, b), s.L); s.fast = V >= 17; s.proof = 'EKP3QZ.chk_of (by decide +kernel)' if s.fast else 'by decide +kernel'
    def st(s, q, h='psH', p='ps', flat=False): lo, hi = ('(%s)' % ', '.join(q[5]), '(%s)' % ', '.join(q[6])) if flat else (q[3], q[4]); return 'chkP %s %s %s %s %d %s %s %s %s = true' % (h, p, s.full, s.rn, s.E, s.pp, q[0], lo, hi)
    def df(s, q): return 'noncomputable def %s : TrP := %s' % (q[0], tree_text(q[2]) if q[1] == 'piece' else '.sp %d (%d) %sl %su' % (q[2][1], q[2][2], q[0], q[0]))
    def th(s, q, taken=False): return 'theorem %s_c : %s := %s' % (q[0], s.st(q), 'chk_sp%d %sl_c %su_c' % (q[2][1], q[0], q[0]) if q[1] == 'node' else '%s_s' % q[0] if taken else s.proof)
    def pieces(s): return [q for q in s.L if q[1] == 'piece']
# ---- the module of one tube
def hexl(v): return 'nat_lit 0x%x' % v if v >= 10 ** 18 else '%d' % v
def sgn(v): return '(%s)' % (hexl(v) if v >= 0 else '-' + hexl(-v))
_box = None
def box_text(name, c, h, cert):
    """PK2.<name>: data, checks and the theorems tube and loc of one single zero cell"""
    global _box
    if _box is None: _box = open(HERE + '/box_layout.txt').read()
    pr2 = lambda L: '[%s]' % ', '.join('(%s, %s)' % (hexl(a), hexl(b)) for a, b in L)
    F = dict(NAME=name, CENTRE=', '.join(c), HALF=', '.join(h), RAD=', '.join(hexl(v) for v in cert['radN']), RIN=', '.join(hexl(v) for v in cert['rinN']), PCS=',\n  '.join('[%s]' % ', '.join('((%d, %d, %d), %s)' % (t[0], t[1], t[2], sgn(v)) for t, v in cs) for cs in cert['pcs']),
             CEN=',\n  '.join(pr2(L) for L in cert['cen_st']), INV=',\n  '.join('[%s]' % ', '.join(pr2(e) for e in row) for row in cert['Y_st'])); o = _box
    for k, v in F.items(): o = o.replace('@%s@' % k, v)
    return o
SEC = '''section box
open PK2 PK2.RG MixTM5 MixTMS MixTMKitsW192 PK2.%s EKP1 EKX1.PK

noncomputable def T : PTube1 := ⟨K10, K10_lok, wd, ts6, tsY, pcs, parSt, lamSt, cenSt, radN, 12, KPT0RowsV1.body, KPT0RowsV1.outB, 0⟩

theorem boxOK : BoxOK T where
  ok := ⟨by decide +kernel, by decide +kernel, by decide +kernel, KPT0RowsV1.hwf, fun q => tube q⟩
  hN := rfl
  hb := rfl
  ho := rfl
  hB := by decide +kernel
  hcen1 := by decide +kernel
  hsgd := hsgd_of T rfl rfl (by decide +kernel)
end box

'''
HP = 'theorem %s : %s.pcs = [[((0, 0, 0), %d), ((1, 0, 0), %d)], [((0, 0, 0), %d), ((0, 1, 0), %d)], [((0, 0, 0), %d), ((0, 0, 1), %d)]] := rfl\n'
def chk_text(ab, full): return HP % (('hp', 'T') + tuple(ab)) + 'theorem pH : polsB T.K (outC T 0 %s A1K.HoldProgT2.nzBody A1K.HoldProgT2.nzOut) psH i3H = true := by decide +kernel\ntheorem pA : polsB T.K (outC T 0 %s QaProgT2.nzBody QaProgT2.nzOut) ps (ix %s) = true := by decide +kernel\n' % (W1, W1, 'true' if full else 'false')
def light_part(name, V, kit, ab, full, P):
    """what the later forms add at the end of the module of a tube: (imports, text)"""
    return kit_imports(kit, False), HD + '/-! tube, polynomials and their checks of the new small box EKP3QN.%s (escKprod3, 2026-12-24, py/ql/ek3_ql_emitB_v%d.py; input 33b) -/\n\nnamespace EKP3QN.%s\n\n' % (name, V, name) + SEC % name + opens(kit) + '\n\n' + P.defs() + chk_text(ab, full) + 'end EKP3QN.%s\n\n#print axioms EKP3QN.%s.boxOK\n#print axioms EKP3QN.%s.pA\n' % (name, name, name)
def light_tube(name, V, ab): return imports('EKX1.PK2JoinV1', 'A1K.CutJoinV1', 'A1K.TransferV1'), HD + '/-! tube of the small box EKP3QN.%s round a rectangle that the kills leave out (escKprod3, 2026-12-24, py/ql/ek3_ql_emitB_v%d.py; input 33b) -/\n\nnamespace EKP3QN.%s\n\n' % (name, V, name) + SEC % name + HP % (('hp', 'T') + tuple(ab)) + '\nend EKP3QN.%s\n\n#print axioms EKP3QN.%s.boxOK\n' % (name, name)
def merged(t, part):
    """imports behind the imports, text at the end"""
    L = t.split('\n'); k = max(i for i, l in enumerate(L) if l.startswith('import ')); have = {l for l in L if l.startswith('import ')}; L[k + 1:k + 1] = [l for l in part[0].split('\n') if l and l not in have]; return '\n'.join(L).rstrip('\n') + '\n\n' + part[1]
# ---- cells
def rel(pos, up):
    """a cell in coordinates of the finished box, seen from the box up (None = the finished box): E, lower, upper corner"""
    E, lo, hi = pos; v = [[FR(q[k], 2 ** E) for k in range(3)] for q in (lo, hi)]
    if up is not None: w = [[FR(q[k], 2 ** up[0]) for k in range(3)] for q in up[1:3]]; v = [[(2 * v[j][k] - w[0][k] - w[1][k]) / (w[1][k] - w[0][k]) for k in range(3)] for j in (0, 1)]
    e = 0
    while any((q * 2 ** e).denominator != 1 for r in v for q in r): e += 1
    return e, [int(q * 2 ** e) for q in v[0]], [int(q * 2 ** e) for q in v[1]]
class Lot:
    """names of one lot"""
    def __init__(s, z, n, lab, kk, rn, fab): s.z, s.n, s.lab, s.kk, s.rn, s.fab = z, n, lab, kk, rn, fab; s.box = 'KT2a1%sC%04d' % (lab, n); s.lnk = 'EKL7.T2a1.B%s_%02d' % (lab, kk); s.FN = '%s.%s' % (s.lnk, s.box); s.RS = 'EKP3QN.KT2aq%sn%04dRs' % (lab, n); s.RSN = s.RS + '.Rs'
    def nm(s, i): return 'KT2aq%sn%04dC%04d' % (s.lab, s.n, i)
def cells_text(lot, kids, up, ab, bx, posof, about, holof):
    """the cells that other boxes do, and why; kids: ['c', i] box i, ['o', r, e, lo, hi] outside of the region, ['t', e, lo, hi] a rectangle that is left out (seen from the box)"""
    if not kids: return ''
    R_ = []; ks = []; hol = any(k[0] == 't' or k[0] == 'c' and holof(k[1]) for k in kids); KO = 'KOut T %s %s' % (lot.rn, lot.RSN) if hol else 'KOn T %s' % lot.rn; FN = lot.FN
    for k in kids:
        if k[0] == 'c': pos = posof(k[1]); e, l, h = rel(pos, up)
        elif k[0] == 't': e, l, h = k[1:4]
        else: e, l, h = k[2:5]
        R_.append((e, l, h)); i0 = len(ks)
        if k[0] == 't': ks.append('kOut_rect T %s %s %s' % (lot.rn, lot.RSN, D_))
        elif k[0] == 'c':
            m = 'EKP3QN.' + lot.nm(k[1]); o = 'kOut' if holof(k[1]) else 'kOn'
            if up is not None:
                q = '(' + o + '_transfer %s.T %s.T %s.boxOK %s.boxOK rfl %s %s hpF (by decide) (by decide) (by decide) %s %s.hp %d %s %s %s %s %s %s.kill)' % (FN, m, FN, m, D_, ab_(lot.fab), ab_(about(k[1])), m, pos[0], z3(pos[1]), z3(pos[2]), D_, D_, D_, m)
                ks.append(o + '_down %s.T T %s.boxOK %s rfl %s %s hpF %s hp %d %s %s %s %s %s %s\n   %s' % (FN, FN, bx, D_, ab_(lot.fab), ab_(ab), up[0], z3(up[1]), z3(up[2]), D_, D_, D_, D_, q))
            else: ks.append(o + '_transfer T %s.T %s %s.boxOK rfl %s %s hp (by decide) (by decide) (by decide) %s %s.hp %d %s %s %s %s %s %s.kill' % (m, bx, m, D_, ab_(ab), ab_(about(k[1])), m, e, z3(l), z3(h), D_, D_, D_, m))
        else: ks.append('kOn_out T %d %s' % (k[1], D_))
        if hol and k[0] != 't' and not (k[0] == 'c' and holof(k[1])): ks[i0] = 'kOut_of_kOn %s\n  (%s)' % (lot.RSN, ks[i0])
    ends = lambda e, l, h: '((%s), (%s), (%s))' % tuple('lP (%d) (%d) %d (%d), lP (%d) (%d) %d (%d)' % (ab[2 * k], ab[2 * k + 1], e, l[k], ab[2 * k], ab[2 * k + 1], e, h[k]) for k in range(3)); sep = lambda e, l, h: ' '.join('(lP (%d) (%d) %d (%d))' % (ab[2 * k], ab[2 * k + 1], e, w[k]) for k in range(3) for w in (l, h))
    t = (HP % (('hpF', FN + '.T') + tuple(lot.fab)) + '\n' if up is not None and any(k[0] == 'c' for k in kids) else '') + 'noncomputable def cl : List Cell := [%s]\n\n' % ',\n  '.join(ends(*q) for q in R_) + ''.join('theorem kc%d : %s %s :=\n  %s\n' % (i, KO, sep(*q), k) for i, (q, k) in enumerate(zip(R_, ks)))
    return t + '\ntheorem hcl : ∀ b ∈ cl, %s b.1.1 b.1.2 b.2.1.1 b.2.1.2 b.2.2.1 b.2.2.2 :=\n  %sList.forall_mem_nil _%s\n\n' % (KO, ''.join('List.forall_mem_cons.mpr ⟨kc%d, ' % i for i in range(len(ks))), '⟩' * len(ks))
def kill_text(lot, ab, E, full, cells, hol):
    fl = 'true' if full else 'false'
    if hol: return '''theorem kill : ∀ y ∈ Reg psi2 abt2 T, InReg %s y.1 → Z10 y.1 y.2 → (∀ b ∈ %s, ¬ InR b y.1) → LeafK y :=
  leafK_regOut T %s %s hp (by decide) (by decide) (by decide)
    (kOut_treeCP T rfl %s (pcs_ok T (by decide) hp) boxOK.ok.hk %s hp (by decide) (by decide) (by decide) %s %s %s 0 %s (by decide +kernel) psH ps %s pH pA %d tr tr_c cl %s hcl) %s

''' % (lot.rn, lot.RSN, D_, ab_(ab), D_, ab_(ab), lot.RSN, D_, lot.rn, W1, fl, E, D_, D_)
    return '''theorem kill : ∀ y ∈ Reg psi2 abt2 T, InReg %s y.1 → Z10 y.1 y.2 → LeafK y :=
  leafK_reg T %s %s hp (by decide) (by decide) (by decide)
    (%s T rfl %s (pcs_ok T (by decide) hp) boxOK.ok.hk %s hp (by decide) (by decide) (by decide) %s %s 0 %s (by decide +kernel) psH ps %s pH pA %d tr tr_c %s) %s

''' % (lot.rn, D_, ab_(ab), 'kOn_treeCP' if cells else 'kOn_treeP', D_, ab_(ab), D_, lot.rn, W1, fl, E, ('cl %s hcl' % D_) if cells else D_, D_)
# ---- check modules, joins, the finished box
def side_modules(lot, pk, m, r, T, P, only=None):
    """{module: text} of the check modules (and of the data module of the older forms); r['bins'] = number of pieces in each, r['vs'] = form, words and corners of each"""
    o = {}; full = '%s.%s' % (pk, m); Q = T.pieces(); k0 = 0; V, kit = r['v'], r['kit']
    if r['bins'] and V <= 15 and (only is None or only.endswith('D')): vd = r.get('vd', V); o[full + 'D'] = kit_imports(kit, False) + '\n' + HD + head_check(full + 'D', vd, 'models and trees', full, lot.z, lot.lab, lot.n, kit) + P.defs() + '\n\n'.join(T.df(q) for q in T.L) + '\n\nend %s\n\n#print axioms %s.tr\n' % (full, full)
    for k, n in enumerate(r['bins']):
        b = Q[k0:k0 + n]; k0 += n; k1 = k + 1; nm = '%sS%d' % (full, k1)
        if only is not None and only != nm: continue
        v, w, fl = r['vs'][k]; h = head_check(nm, v, 'kernel checks of %d subtrees' % n, full, lot.z, lot.lab, lot.n, kit, WORDS[w])
        if v <= 15: o[nm] = 'import %sD\n' % full + '\n' + HD + h + '\n'.join(T.th(q) for q in b) + '\n\nend %s\n\n#print axioms %s.%s_c\n' % (full, full, b[-1][0]); continue
        pf = 'EKP3QZ.chk_of (by decide +kernel)' if v >= 17 else 'by decide +kernel'
        o[nm] = kit_imports(kit, v >= 17) + '\n' + HD + h + P.defs('S%d' % k1).replace('def psHS', 'def psHS', 1) + ''.join(T.df(q) + '\n\ntheorem %s_s : %s := %s\n\n' % (q[0], T.st(q, 'psHS%d' % k1, 'psS%d' % k1, fl), pf) for q in b) + 'end %s\n\n#print axioms %s.%s_s\n' % (full, full, b[-1][0])
    return o
WORDS = ['', '(bounds of the statements evaluated by escKleaf1b, py/litbounds_v2.py) ']
def body_text(T, r, P):
    """trees and statements of a join: (text before the statements, statements)"""
    n = sum(r['bins']); Q = T.pieces(); assert n in (0, len(Q)), 'every piece or none stands in check modules'
    if n and r['v'] <= 15: return '', '\n'.join(T.th(q) for q in T.L if q[1] == 'node')
    d = '\n\n'.join(T.df(q) for q in T.L if not (n and q[1] == 'piece')) + '\n\n'; s = r.get('style', 0)
    if s >= 2: return d, 'theorem tr_c : %s := %s' % (T.st(T.L[-1]), JOIN[s])          # one proof term for the whole tree
    if s == 1:                                                                          # inner nodes without a written statement
        of = [k + 1 for k, b in enumerate(r['bins']) for _ in range(b)]; k_ = {q[0]: k for q, k in zip(Q, of)}; o = []; used = set()
        for q in T.L:
            if q[0] == 'tr' or q[1] == 'piece' and not n: o.append(T.th(q, bool(n)))
            elif q[1] == 'node': o.append('noncomputable def %s_c := chk_sp%d %sl_c %su_c' % (q[0], q[2][1], q[0], q[0]))
            else: k = k_[q[0]]; used.add(k); o.append('noncomputable def %s_c := cvS eH%d eP%d %s_s' % (q[0], k, k, q[0]))
        h = CVS if used else ''; h += ''.join('theorem eH%d : psHS%d = psH := rfl\ntheorem eP%d : psS%d = ps := rfl\n' % (k, k, k, k) for k in sorted(used)); return h + ('\n' if h else '') + d, '\n'.join(o)
    return d, '\n'.join(T.th(q, bool(n)) for q in T.L)
JOIN = {2: 'tree_join%', 3: 'tree_join2%'}
CVS = """theorem cvS {a a' b b' : List Pol} {f : Bool} {H : List Row} {E : ℕ} {pA pB pt : ℚ × ℚ} {t : TrP} {lo hi : ℤ × ℤ × ℤ} (ha : a = a') (hb : b = b') (h : chkP a b f H E pA pB pt t lo hi = true) : chkP a' b' f H E pA pB pt t lo hi = true := by
  subst ha hb; exact h
"""
def join_import(t, r):
    """the import of the tree join behind the last import"""
    s = r.get('style', 0)
    if s < 2: return t
    L = t.split('\n'); k = max(i for i, l in enumerate(L) if l.startswith('import ')); L.insert(k + 1, 'import EKP3QZ.JoinV%d' % (s - 1)); return '\n'.join(L)
def side_imports(full, r): return (imports(full + 'D') if r['bins'] and r['v'] <= 15 else '') + imports(*['%sS%d' % (full, k + 1) for k in range(len(r['bins']))])
def join_text(lot, i, r, T, P, posof, about, holof):
    """EKP3QN.<box>: the kill over one small box"""
    m = lot.nm(i); full = 'EKP3QN.' + m; V, kit = r['v'], r['kit']; hol = any(k[0] == 't' or k[0] == 'c' and holof(k[1]) for k in r['kids']); kids = [k[1] for k in r['kids'] if k[0] == 'c']; a, b = body_text(T, r, P); light = V >= 19; ab = r['ab']
    t = imports('EKP3QB.' + m) + (imports('EKP3QZ.HoleV1', lot.RS) if hol else '') + side_imports(full, r) + imports(*['EKP3QN.' + lot.nm(k) for k in kids]) + (imports(lot.lnk, 'EKP3QT.DownV1') if kids else '') + kit_imports(kit, V >= 17) + '\n' + HD
    t += "/-! # %s (escKprod3, 2026-12-23, py/ql/ek3_ql_emitB_v%d.py; input 33b): a new small box of chart K' (cell of PK2.%s, zero %s) and its kill over the region rows %s -/\n\nnamespace %s\n\n" % (full, V, lot.box, lot.z, lot.rn, full)
    if not light: t += SEC % m
    t += opens(kit) + (' EKP3QZ.Hole' if hol else '') + '\n\n'; old = r['bins'] and V <= 15
    t += a + b + '\n\n' if light else ('' if old else P.defs()) + a + chk_text(ab, r['full']) + b + '\n\n'
    c = cells_text(lot, r['kids'], r['pos'], ab, 'boxOK', posof, about, holof); return join_import(t + c + kill_text(lot, ab, r['E'], r['full'], bool(c), hol) + 'end %s\n\n#print axioms %s.kill\n' % (full, full), r)
def finished_text(lot, r, T, P, posof, about, holof):
    """EKP3QK.<BOX>: the kill over the finished box"""
    full = 'EKP3QK.' + lot.box; V, kit = r['v'], r['kit']; hol = any(k[0] == 't' or k[0] == 'c' and holof(k[1]) for k in r['kids']); kids = [k[1] for k in r['kids'] if k[0] == 'c']; a, b = body_text(T, r, P); ab = r['ab']; old = r['bins'] and V <= 15
    t = imports(lot.lnk) + (imports('EKP3QZ.HoleV1', lot.RS) if hol else '') + side_imports(full, r) + imports(*['EKP3QN.' + lot.nm(k) for k in kids]) + imports('A1K.TransferV1', 'A1K.CutJoinV1', 'EKP3%s.SplitV1' % kit, 'EKP3QL.PcsV1', 'EKP3QL.RowsV1', *(['EKP3QZ.CopyV1'] if V >= 17 else [])) + '\n' + HD
    t += '/-! # %s (escKprod3, 2026-12-23, py/ql/ek3_ql_emitB_v%d.py; input 33b): `LeafK` at every `Z10` zero of the finished box PK2.%s (zero %s, label6 %s) with its mass in the closed rows %s -/\n\nnamespace %s\n\n%s %s.%s\n\n' % (full, V, lot.box, lot.z, lot.lab, lot.rn, full, opens(kit) + (' EKP3QZ.Hole' if hol else ''), lot.lnk, lot.box)
    t += P.defs() + chk_text(ab, r['full']) + a + b + '\n\n' if V >= 19 else ('' if old else P.defs()) + a + chk_text(ab, r['full']) + b + '\n\n'
    c = cells_text(lot, r['kids'], None, ab, 'boxOK', posof, about, holof); return join_import(t + c + kill_text(lot, ab, r['E'], r['full'], bool(c), hol) + 'end %s\n\n#print axioms %s.kill\n' % (full, full), r)
def rects_text(lot, V, R):
    """EKP3QN.<lot>Rs: the rectangles that the kills leave out; R = [[E, lower, upper], ..]"""
    ab = lot.fab; e3 = lambda e, l, h: '((%s), (%s), (%s))' % tuple('lP (%d) (%d) %d (%d), lP (%d) (%d) %d (%d)' % (ab[2 * k], ab[2 * k + 1], e, l[k], ab[2 * k], ab[2 * k + 1], e, h[k]) for k in range(3))
    return 'import EKP3QZ.HoleV1\n\nset_option autoImplicit false\n\n/-! # %s (escKprod3, 2026-12-24, py/ql/ek3_ql_emitB_v%d.py; input 33b): the rectangles of the parameters (A, B, t) that the kills of the finished box PK2.%s (zero %s) leave out: places where T1 and H fail together, killed by the third order test (R3A3E1BZ256) -/\n\nnamespace %s\n\nopen A1K.Cut EKP3QX\n\nnoncomputable def Rs : List Cell := [%s]\n\nend %s\n\n#print axioms %s.Rs\n' % (lot.RS, V, lot.box, lot.z, lot.RS, ',\n  '.join(e3(*q) for q in R), lot.RS, lot.RS)
