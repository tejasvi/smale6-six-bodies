"""part 4 of flat_cell_v1.py (run inside it): module FWSE.UZ.V<ID>: the closed cell lies in the boxes (FWSE.X.cover), cuts of the tiler, parts outside of the cell excluded by one half-space or one bound of a mass ratio."""
def walltext(CD_, O_, v3_, gmn, gmx, U_):   # lines for the region up to one plane or between two planes g = const; the planes stand 2^-20 inside the last boxes
    from fractions import Fraction as F_
    a1 = int(F_(gmn) * U_) + (1 << 44) if gmn else None; a2 = int(F_(gmx) * U_) - (1 << 44) if gmx else None; bx = ['(%s, %s)' % (v3_(l), v3_(h)) for l, h in O_]
    if gmn and gmx:
        assert len(O_) == 2 and O_[0][1][1] < a1 and a2 < O_[1][0][1]
        return ['/-- the slab between two planes parallel to the escape surface: law value from %s to %s (in units 2^-64; as inequalities in the masses: FWSE.X.mem_GGe, FWSE.X.mem_GLe) -/' % (F_(a1, U_), F_(a2, U_)), 'def W : Set (Fin 3 → ℝ) := GGe %s (%d) ∩ GLe %s (%d)' % (CD_, a1, CD_, a2),
                'theorem hO : ∀ b ∈ O, ∀ ρ ∈ OB %s b, ρ ∉ W := by' % CD_, '  intro b hb ρ hρ hw', '  have hb1 : b ∈ [%s, %s] := hb' % tuple(bx), '  rcases List.mem_cons.mp hb1 with h | h',
                '  · exact gge_out (C := %s) (a := %d) (O := [%s]) (by decide +kernel) b (List.mem_singleton.mpr h) ρ hρ hw.1' % (CD_, a1, bx[0]), '  · exact gle_out (C := %s) (a := %d) (O := [%s]) (by decide +kernel) b h ρ hρ hw.2' % (CD_, a2, bx[1]), 'theorem hW : IsClosed W := (isClosed_GGe _ _).inter (isClosed_GLe _ _)', '']
    a_ = a2 if gmx else a1; nm_, op_, out_ = ('GLe', 'at most', 'gle_out') if gmx else ('GGe', 'at least', 'gge_out')
    return ['/-- the wall parallel to the escape surface: law value %s %s (in units 2^-64; as an inequality in the masses: FWSE.X.mem_%s) -/' % (op_, F_(a_, U_), nm_), 'def W : Set (Fin 3 → ℝ) := %s %s (%d)' % (nm_, CD_, a_), 'theorem hO : ∀ b ∈ O, ∀ ρ ∈ OB %s b, ρ ∉ W := %s (by decide +kernel)' % (CD_, out_), 'theorem hW : IsClosed W := isClosed_%s _ _' % nm_, '']
ADR = {q.split('\t')[0]: int(q.split('\t')[1]) for q in open(OUT + '/ADDR_%s.tsv' % ID)}; pl = [i, j, k, l]; X3 = [(1, 0, 0), (-1, 1, 0), (0, -1, 1)]; neg = lambda n: tuple(-v for v in n)
def toP(n): b = (-(n[0] + n[1] + n[2]), n[0], n[1], n[2]); e = [b[q] for q in pl]; return (3 * e[0] + 2 * (e[1] + e[3]), e[1] + e[2] + e[3], e[3], 2 * (e[1] + e[2] + e[3]))
mrat = lambda a, b: tuple(int(a == q) - int(b == q) for q in (1, 2, 3)); A = []; low = {}; up = {}
for a in range(3):
    if IJK[a]: low[a] = 3 + len(A); A.append((251 ** IJK[a], 125 ** IJK[a], X3[a]))
    else: low[a] = a
    up[a] = 3 + len(A); A.append((125 ** (IJK[a] + 1), 251 ** (IJK[a] + 1), neg(X3[a])))
if z.get('cap'): A.append((1, 264, (0, 0, -1)))
F_ = [(1, 1, q) for q in X3] + A
def prod(ix):
    p = q = 1; n = [0, 0, 0]
    for q_ in ix: h = F_[q_]; p *= h[0]; q *= h[1]; n = [x + y for x, y in zip(n, h[2])]
    return p, q, tuple(n)
def follows(b, ix): a = prod(ix); return a[2] == tuple(b[2]) and a[1] > 0 and b[0] * a[1] <= a[0] * b[1]
def bound(n): c = (n[0] + n[1] + n[2], n[1] + n[2], n[2]); return [low[a] if c[a] > 0 else up[a] for a in range(3) for _ in range(abs(c[a]))]
def leastn(n): p, q, _ = prod(bound(n)); return p, q
def least(a, b): return leastn(mrat(a, b))   # least value of m_a / m_b on the cell
ad = lambda a, b: tuple(x + y for x, y in zip(a, b)); nlo = ad(ad(mrat(j, i), mrat(j, i)), mrat(j, k)); nhi = ad(mrat(i, j), mrat(i, k))   # m_j^3 / (m_i^2 m_k), m_i^2 / (m_j m_k)
SQ = lambda p, q: math.isqrt((p << 256) // q)   # floor of 2^128 sqrt(p / q)
GMN, GMX = z.get('gmin'), z.get('gmax'); ED = [[i64(v) for v in e] for e in z['ed']]; V = 1 << 128; s = SQ(*least(j, k)); lo0 = U * s // V - 2; s = SQ(*least(k, j)); hi0 = U * V // s + 2; s = SQ(*leastn(nlo)); lo1 = U * s // (4 * V) - 2; s = SQ(*leastn(nhi)); hi1 = U * V // (4 * s) + 2; p, q = least(l, j); lo2 = U * p // q - 1; p, q = least(j, l); hi2 = U * q // p + 1
_le = lambda P, Q, r: P * r[1] <= r[0] * Q   # P / Q <= r (exact;
def _dn(v, ok):   # the largest whole number near v that passes
    v += 2
    while not ok(v): v -= 1
    return v
def _up(v, ok):   # the smallest
    v -= 2
    while not ok(v): v += 1
    return v
_a, _b, _c, _d, _f, _g = least(j, k), least(k, j), leastn(nlo), leastn(nhi), least(l, j), least(j, l)
lo0 = _dn(lo0, lambda v: _le(v * v, U * U, _a)); hi0 = _up(hi0, lambda v: _le(U * U, v * v, _b)); lo1 = _dn(lo1, lambda v: _le(16 * v * v, U * U, _c)); hi1 = _up(hi1, lambda v: _le(U * U, 16 * v * v, _d)); lo2 = _dn(lo2, lambda v: _le(v, U, _f)); hi2 = _up(hi2, lambda v: _le(U, v, _g))
LO, HI = [min(a, e[0]) for a, e in zip((lo0, lo1, lo2), ED)], [max(a, e[-1]) for a, e in zip((hi0, hi1, hi2), ED)]
if GMN or GMX: assert (not GMX or ED[1][-1] == int(Q(GMX) * U)) and (not GMN or ED[1][0] == int(Q(GMN) * U)), 'the grid does not end at the wall'; LO, HI = [v - v % 2 for v in LO], [v + v % 2 for v in HI]   # even ends for the open box
OPN = []
def opbox(lo, hi): OPN.append((list(lo), list(hi))); BXO[1048576 + len(OPN) - 1] = OPN[-1]; stat['op'] = stat.get('op', 0) + 1; return ('lf', 1048576 + len(OPN) - 1)
BXO = {}
bds = [(LO[0] ** 2, U ** 2, mrat(j, k)), (U ** 2, HI[0] ** 2, mrat(k, j)), (1, 1, mrat(k, j)), ((4 * LO[1]) ** 2, U ** 2, nlo), (U ** 2, (4 * HI[1]) ** 2, nhi), (LO[2], U, mrat(l, j)), (U, HI[2], mrat(j, l))]
cb = [bound(b[2]) for b in bds]
if not all(follows(b, c) for b, c in zip(bds, cb)): say('ROOT BOX', [follows(b, c) for b, c in zip(bds, cb)]); sys.exit(6)
HP = [([q], (h[0], h[1], toP(h[2])), math.log(h[0]) - math.log(h[1])) for q, h in enumerate(F_)]
for a, b in itertools.permutations(range(4), 2): c = bound(mrat(a, b)); p, q, n = prod(c); (len(c) > 1) and HP.append((c, (p, q, toP(n)), math.log(p) - math.log(q)))
upN = lambda e, lo, hi: hi ** e if e >= 0 else U ** -e; upD = lambda e, lo, hi: U ** e if e >= 0 else lo ** -e
def out1(w, lo, hi):
    p, q, e = w; R_ = [(lo[0], hi[0]), (lo[1], hi[1]), (lo[2], hi[2])]; x = q * ((V + hi[0] ** 2) ** e[3] if e[3] >= 0 else V ** -e[3]); y = p * (V ** e[3] if e[3] >= 0 else (V + lo[0] ** 2) ** -e[3])
    for e_, (a, b) in zip(e, R_): x *= upN(e_, a, b); y *= upD(e_, a, b)
    return x < y
used = {}; stat = dict(no=0, split=0, lf=0, nd=0); lg = lambda v: math.log(v) - 64 * math.log(2)
def exclude(lo, hi, dep=0):
    a = [lg(v) for v in lo] + [math.log1p((lo[0] / U) ** 2)]; b = [lg(v) for v in hi] + [math.log1p((hi[0] / U) ** 2)]; best = None; b0 = None
    for m, (c, w, r) in enumerate(HP):
        s = (r - sum(e * (y if e > 0 else x) for e, x, y in zip(w[2], a, b))) / sum(abs(e) for e in w[2])
        if b0 is None or s > b0[0]: b0 = (s, m)
        if s > 1e-13 and (best is None or (m < len(F_) or m in used, s) > best[0]): best = ((m < len(F_) or m in used, s), m)
    if best is not None and out1(HP[best[1]][1], lo, hi): used[best[1]] = used.get(best[1], 0) + 1; stat['no'] += 1; return '.no'
    if dep >= 120 or stat['split'] > 200000: say('REGION NOT EXCLUDED', [v / U for v in lo], [v / U for v in hi], np.round(WC.masses(i, j, k, [(x + y) / 2 / U for x, y in zip(lo, hi)]), 6)); sys.exit(6)
    e_ = HP[b0[1]][1][2]; ct = [abs(e_[0]) * (b[0] - a[0]) + abs(e_[3]) * (b[3] - a[3]), abs(e_[1]) * (b[1] - a[1]), abs(e_[2]) * (b[2] - a[2])]; m = max(range(3), key=lambda q: ct[q]); v = (lo[m] + hi[m]) // 2; stat['split'] += 1; h2, l2 = list(hi), list(lo); h2[m] = v; l2[m] = v; return ('nd', m, v, exclude(lo, h2, dep + 1), exclude(l2, hi, dep + 1))
CUT = {(tuple(map(float, c)), tuple(map(float, h))): a_ for c, h, a_ in z['cut']}; LEAF = {q: n for n, q in enumerate(CF)}; EDF = z['ed']
def cell_(c, h, cf, hf):   # c, h exact whole numbers; cf, hf the floats of the tiler (same operations as in place52 / halves)
    if (cf, hf) in LEAF: stat['lf'] += 1; return ('lf', ADR[nm[LEAF[cf, hf]]])
    if (cf, hf) in CUT:
        m = CUT[cf, hf]; assert h[m] % 2 == 0; q = h[m] // 2; h2 = tuple(q if a == m else v for a, v in enumerate(h)); stat['nd'] += 1; hg = list(hf); hg[m] /= 2; hg = tuple(hg); o = []
        for s_ in (-1, 1): cg = list(cf); cg[m] += s_ * hg[m]; o.append(cell_(tuple(v + s_ * q if a == m else v for a, v in enumerate(c)), h2, tuple(cg), hg))
        return ('nd', m, c[m], o[0], o[1])
    return exclude([a - b for a, b in zip(c, h)], [a + b for a, b in zip(c, h)])
def grid(lo, hi):
    for m in range(3):
        if lo[m] < ED[m][0]: h2, l2 = list(hi), list(lo); h2[m] = l2[m] = ED[m][0]; return ('nd', m, ED[m][0], opbox(lo, h2) if m == 1 and GMN else exclude(lo, h2), grid(l2, hi))
        if hi[m] > ED[m][-1]: h2, l2 = list(hi), list(lo); h2[m] = l2[m] = ED[m][-1]; return ('nd', m, ED[m][-1], grid(lo, h2), opbox(l2, hi) if m == 1 and GMX else exclude(l2, hi))
    I = [(ED[m].index(lo[m]), ED[m].index(hi[m])) for m in range(3)]; m = max(range(3), key=lambda m: I[m][1] - I[m][0])
    if I[m][1] - I[m][0] == 1: return cell_(tuple((a + b) // 2 for a, b in zip(lo, hi)), tuple((b - a) // 2 for a, b in zip(lo, hi)), tuple(float((EDF[q][I[q][0]] + EDF[q][I[q][1]]) / 2) for q in range(3)), tuple(float((EDF[q][I[q][1]] - EDF[q][I[q][0]]) / 2) for q in range(3)))
    v = ED[m][(I[m][0] + I[m][1]) // 2]; h2, l2 = list(hi), list(lo); h2[m] = l2[m] = v; return ('nd', m, v, grid(lo, h2), grid(l2, hi))
tr = grid(LO, HI); D = sorted((m for m in used if m >= len(F_)), key=lambda m: -used[m]); W_ = [(p, q, toP(n)) for p, q, n in F_] + [HP[m][1] for m in D]; BXA = {ADR[nm[n]]: ([a - b for a, b in zip(c, h)], [a + b for a, b in zip(c, h)]) for n, (c, h) in enumerate(CB)}; BXA.update(BXO)
def cov(t, lo, hi):   # the check of Lean
    if t == '.no': return min(lo) > 0 and any(out1(w, lo, hi) for w in W_)
    if t[0] == 'lf': a, b = BXA[t[1]]; return all(a[m] <= lo[m] and hi[m] <= b[m] for m in range(3))
    _, m, v, x, y = t; h2, l2 = list(hi), list(lo); h2[m] = l2[m] = v; return lo[m] <= v <= hi[m] and cov(x, lo, h2) and cov(y, l2, hi)
if not cov(tr, LO, HI): say('THE COVER CHECK FAILS'); sys.exit(6)
if stat['lf'] != len(CB): say('boxes not used in the cover', len(CB) - stat['lf'])
def size(t): return 1 if t == '.no' or t[0] == 'lf' else size(t[3]) + size(t[4])
defs = []; zi = lambda v: 'Int.ofNat (nat_lit %d)' % v; v3 = lambda v: '(%s, %s, %s)' % tuple(zi(x) for x in v)
def txt(t): return '.no' if t == '.no' else '.lf (nat_lit %d)' % t[1] if t[0] == 'lf' else '.nd (nat_lit %d) (%s) (%s) (%s)' % (t[1], zi(t[2]), txt(t[3]), txt(t[4]))
def top(t):
    if size(t) <= 48: defs.append(txt(t)); return 'tr%d' % (len(defs) - 1)
    a = top(t[3]); b = top(t[4]); return '.nd (nat_lit %d) (%s) (%s) (%s)' % (t[1], zi(t[2]), a, b)
tp = top(tr); hs = lambda h: '⟨nat_lit %d, nat_lit %d, (%d, %d, %d)⟩' % (h[0], h[1], *h[2]); ll = lambda c: '[%s]' % ', '.join('[%s]' % ', '.join(map(str, x)) for x in c); ns = 'FWSE.UZ.' + ID
WL_ = walltext('FWSE.%s.C' % SF, OPN, v3, GMN, GMX, U) if GMN or GMX else []; M = ['import FWSE.UZ.U' + ID] + (['import FWSE.WallG'] if WL_ else []) + ['', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '', '/-! # FWSE.UZ.V%s (k2bFold1, generated by flat_cell_v1.py / flat_cover_v1.py): the closed cell %s%s lies in the masses of the %d boxes of one zero in the flat chart of the escape surface S(%d;%d,%d) -/' % (ID, CELL, ' with m3 at most 264' if z.get('cap') else '', len(CB), i, j, k), '', 'namespace ' + ns, '', 'open FWSG FWSE FWSE.Z FWSE.K FWSE.X Set', '', 'noncomputable section', '',
     '/-- the closed cell %s of the grid 251/125, no margin%s -/' % (CELL, ', and m3 at most 264' if z.get('cap') else ''), 'def A : List Hs := [%s]' % ', '.join(hs(h) for h in A), '/-- bounds of mass ratios on the cell -/', 'def D : List Hs := [%s]' % ', '.join(hs(prod(HP[m][0])) for m in D), '/-- no box is open -/', 'def O : List (FWSG.Tree.V3 × FWSG.Tree.V3) := [%s]' % ', '.join('(%s, %s)' % (v3(l_), v3(h_)) for l_, h_ in OPN), ''] + WL_
M += ['def tr%d : FWSG.Tree.Tr := %s' % (n, s) for n, s in enumerate(defs)] + ['/-- the cuts -/', 'def tr : FWSG.Tree.Tr := ' + tp, '', '/-- **the closed cell lies in the masses of the boxes** -/', 'theorem cov : Rg A ⊆ M ∪ ⋃ b ∈ O, OB FWSE.%s.C b :=' % SF, '  cover (C := FWSE.%s.C) (D := D) (lo := %s) (hi := %s)' % (SF, v3(LO), v3(HI)), '    (cb := %s)' % ll(cb), '    (cd := %s) (tr := tr)' % ll([HP[m][0] for m in D]), '    fit (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)', '',
      '/-- **one zero over the whole closed cell**: closed, open at its zeros, exactly one chart zero over every mass, the kill at every zero -/', 'theorem cell : RecX Kd (Rg A) (Zs ∩ Prod.fst ⁻¹\' Rg A) := cell_rec rx cov', 'open GBC127A1.TP NKTube NKTube.DC10 in', '/-- the same for the states -/', 'theorem cell_facts : TubeFacts (RecX.tube Kd (Rg A) (Zs ∩ Prod.fst ⁻¹\' Rg A)) (Rg A) := cell.facts.1', 'open GBC127A1.TP NKTube NKTube.DC10 in', 'theorem cell_kill : ∀ y ∈ RecX.tube Kd (Rg A) (Zs ∩ Prod.fst ⁻¹\' Rg A), Z10 y.1 y.2 → TriHoldQ y := cell.facts.2.2.2', '', 'end', '', 'end ' + ns, '', '#print axioms %s.cov' % ns, '#print axioms %s.cell' % ns, '#print axioms %s.cell_facts' % ns, '#print axioms %s.cell_kill' % ns, '']
if WL_: M = [m.replace("⁻¹' Rg A", "⁻¹' (Rg A)").replace('(Rg A)', '(Rg A ∩ W)').replace('cell_rec rx cov', 'cell_recW rx cov hW hO') if m.startswith('theorem cell') else m.replace('**one zero over the whole closed cell**', '**one zero over the closed cell up to the wall**') for m in M]
open('%sUZ/V%s.lean' % (F, ID), 'w').write('\n'.join(M)); open(OUT + '/build.txt', 'a').write('FWSE.UZ.V%s\t17\n' % ID); say('COVER boxes', stat['lf'], 'cuts', stat['nd'], 'parts outside', stat['no'], 'cut again there', stat['split'], 'half-spaces', len(A), 'ratio bounds', len(D)); say('SOURCES DONE')
