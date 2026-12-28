"""part 4 of flat_cell_v1.py (run inside it): module FWSU.UZ.V<ID>: the closed cell lies in the boxes (FWSU.X.cover), cuts of the tiler, parts outside of the cell excluded by one half-space or one bound of a mass ratio."""
PLB, PTB = os.environ.get('PLANE'), os.environ.get('TOP')   # the exact planes a/b of the law value (Lean: LGe b, b = 2^64 a/b)
def wallnum(v, side):   # plane v -> (b, a): b = 2^64 v exactly; a = the wall in p between the last box and the plane (units 2^-64)
    b = Q(v) * U; assert b.denominator == 1, v; b = int(b); a = round(float((Q(v) - 1) / 4) ** (1 / 3) * 2 ** 64); ok = (lambda a: (1 << 192) + 4 * a ** 3 <= b << 128) if side < 0 else (lambda a: b << 128 <= (1 << 192) + 4 * a ** 3)
    st = 1 << 20
    while not ok(a): a += side * st
    return b, a
def walltext(CD_, O_, v3_, gmn, gmx, U_):   # region: law value at least PLANE (and at most TOP)
    b1, a1 = wallnum(PLB, -1); assert O_[0][1][1] < a1 and a1 > 1 << 44, 'the plane does not lie inside the first box'
    if not PTB:
        assert len(O_) == 1; return ['/-- the wall parallel to the escape surface: law value at least %s (in units 2^-64) -/' % PLB, 'def W : Set (Fin 3 → ℝ) := LGe %s (%d)' % (CD_, b1), 'theorem hF : ∀ ρ, MOK ρ → ρ ∈ W → CD.FM %s ρ := fun _ hM h => lge_FM (a := %d) (by norm_num) (by norm_num) hM h' % (CD_, a1),
                'theorem hO : ∀ b ∈ O, ∀ ρ ∈ OB %s b, ρ ∉ W := lge_out (a := %d) (by norm_num) (by norm_num) (by decide +kernel)' % (CD_, a1), 'theorem hW : IsClosed W := isClosed_LGe _ _', '']
    b2, a2 = wallnum(PTB, 1); assert len(O_) == 2 and a2 < O_[1][0][1]; bx = ['(%s, %s)' % (v3_(l), v3_(h)) for l, h in O_]
    return ['/-- the slab between two planes parallel to the escape surface: law value from %s to %s (in units 2^-64) -/' % (PLB, PTB), 'def W : Set (Fin 3 → ℝ) := LGe %s (%d) ∩ LLe %s (%d)' % (CD_, b1, CD_, b2), 'theorem hF : ∀ ρ, MOK ρ → ρ ∈ W → CD.FM %s ρ := fun _ hM h => lge_FM (a := %d) (by norm_num) (by norm_num) hM h.1' % (CD_, a1),
            'theorem hO : ∀ b ∈ O, ∀ ρ ∈ OB %s b, ρ ∉ W := by' % CD_, '  intro b hb ρ hρ hw', '  have hb1 : b ∈ [%s, %s] := hb' % tuple(bx), '  rcases List.mem_cons.mp hb1 with h | h',
            '  · exact lge_out (a := %d) (b := %d) (O := [%s]) (by norm_num) (by norm_num) (by decide +kernel) b (List.mem_singleton.mpr h) ρ hρ hw.1' % (a1, b1, bx[0]), '  · exact lle_out (a := %d) (b := %d) (O := [%s]) (by norm_num) (by norm_num) (by decide +kernel) b h ρ hρ hw.2' % (a2, b2, bx[1]), 'theorem hW : IsClosed W := (isClosed_LGe _ _).inter (isClosed_LLe _ _)', '']
ADR = {q.split('\t')[0]: int(q.split('\t')[1]) for q in open(OUT + '/ADDR_%s.tsv' % ID)}; pl = [i, j, k, l]; X3 = [(1, 0, 0), (-1, 1, 0), (0, -1, 1)]; neg = lambda n: tuple(-v for v in n)
def toP(n): b = (-(n[0] + n[1] + n[2]), n[0], n[1], n[2]); e = [b[q] for q in pl]; return (3 * e[0] + 2 * (e[1] + e[3]), e[3], e[3], 2 * (e[1] + e[2]), e[0] + 2 * (e[1] + e[2]), e[3])
mrat = lambda a, b: tuple(int(a == q) - int(b == q) for q in (1, 2, 3)); A = []; low = {}; up = {}
for a in range(3):
    if IJK[a]: low[a] = 3 + len(A); A.append((251 ** IJK[a], 125 ** IJK[a], X3[a]))
    else: low[a] = a
    up[a] = 3 + len(A); A.append((125 ** (IJK[a] + 1), 251 ** (IJK[a] + 1), neg(X3[a])))
if z.get('cap'): A.append((1, 264, (0, 0, -1)))
for h_ in ((z.get('half') or '-').split(':') if (z.get('half') or '-') not in ('-', '') else []): r_, e1_, e2_, e4_ = h_.split(','); a_, b_ = (int(v) for v in (r_.split('/') + ['1'])[:2]); g_ = math.gcd(a_, b_); A.append((a_ // g_, b_ // g_, (int(e1_), int(e2_), int(e4_))))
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
GMN, GMX = z.get('gmin'), z.get('gmax'); ED = [[i64(v) for v in e] for e in z['ed']]; V = 1 << 128; assert GMN and PLB, 'the chart (t, p, V) needs a plane in front of the surface'
_le = lambda P, Q, r: P * r[1] <= r[0] * Q   # P / Q <= r (exact)
def _dn(v, ok):   # the largest whole number near v that passes
    v += 2
    while not ok(v): v -= 1
    return v
def _up(v, ok):   # the smallest
    v -= 2
    while not ok(v): v += 1
    return v
_a, _b, _d = least(j, k), least(k, j), leastn(nhi); (na, nb), (nc, nd) = least(l, i), least(i, l); s = SQ(*_a); lo0 = _dn(U * s // V, lambda v: _le(v * v, U * U, _a)); s = SQ(*_b); hi0 = _up(U * V // s, lambda v: _le(U * U, v * v, _b)); s = SQ(*_d); nH = _up(U * V // (4 * s), lambda v: _le(U * U, 16 * v * v, _d))
ev = lambda v, up: v + v % 2 if up else v - v % 2; lo0, hi0 = ev(min(lo0, ED[0][0]), 0), ev(max(hi0, ED[0][-1]), 1); lo1 = 1 << 44; assert lo1 < ED[1][0] == int(Q(GMN) * U) and (not GMX or ED[1][-1] == int(Q(GMX) * U)), 'the grid does not end at the wall'
hi1 = max(ED[1][-1], 1 << 50)
while not nH << 128 <= (1 << 192) + 4 * hi1 ** 3: hi1 += max(1 << 40, hi1 >> 12)
hi1 = ev(hi1 + (1 << 44 if GMX else 0), 1); lo2 = 3 * na * lo0 * V // (nb * (2 * V + 3 * hi0 ** 2)); hi2 = -(-(nd * hi0 * ((1 << 148) + 4 * hi1 ** 2)) // (2 * nc * V)); lo2, hi2 = ev(min(lo2, ED[2][0]), 0), ev(max(hi2, ED[2][-1]), 1); LO, HI = [lo0, lo1, lo2], [hi0, hi1, hi2]
assert lo2 > 0 and lo2 * nb * (2 * V + 3 * hi0 ** 2) <= 3 * na * lo0 * V and nd * hi0 * ((1 << 148) + 4 * hi1 ** 2) <= 2 * nc * hi2 * V
OPN = []
def opbox(lo, hi): OPN.append((list(lo), list(hi))); BXO[1048576 + len(OPN) - 1] = OPN[-1]; stat['op'] = stat.get('op', 0) + 1; return ('lf', 1048576 + len(OPN) - 1)
BXO = {}
bds = [(LO[0] ** 2, U ** 2, mrat(j, k)), (U ** 2, HI[0] ** 2, mrat(k, j)), (U ** 2, (4 * nH) ** 2, nhi), (na, nb, mrat(l, i)), (nc, nd, mrat(i, l))]
cb = [bound(b[2]) for b in bds]
if not all(follows(b, c) for b, c in zip(bds, cb)): say('ROOT BOX', [follows(b, c) for b, c in zip(bds, cb)]); sys.exit(6)
HP = [([q], (h[0], h[1], toP(h[2])), math.log(h[0]) - math.log(h[1])) for q, h in enumerate(F_)]
for a, b in itertools.permutations(range(4), 2): c = bound(mrat(a, b)); p, q, n = prod(c); (len(c) > 1) and HP.append((c, (p, q, toP(n)), math.log(p) - math.log(q)))
upN = lambda e, lo, hi: hi ** e if e >= 0 else U ** -e; upD = lambda e, lo, hi: U ** e if e >= 0 else lo ** -e
nW = lambda x: V + x * x
nG = lambda x: (1 << 192) + 4 * x ** 3
nF = lambda x: 2 * V + 3 * x * x
evN = lambda D, e, h: h ** e if e >= 0 else D ** -e
evD = lambda D, e, l_: D ** e if e >= 0 else l_ ** -e
def out1(w, lo, hi):
    p, q, e = w; G3 = 1 << 192; x = q * evN(U, e[0], hi[0]) * evN(U, e[1], hi[1]) * evN(U, e[2], hi[2]) * evN(V, e[3], nW(hi[0])) * evN(G3, e[4], nG(hi[1])) * evN(V, e[5], nF(hi[0]))
    y = p * evD(U, e[0], lo[0]) * evD(U, e[1], lo[1]) * evD(U, e[2], lo[2]) * evD(V, e[3], nW(lo[0])) * evD(G3, e[4], nG(lo[1])) * evD(V, e[5], nF(lo[0])); return x < y
used = {}; stat = dict(no=0, split=0, lf=0, nd=0); lg = lambda v: math.log(v) - 64 * math.log(2); AX = (0, 1, 2, 0, 1, 0)   # the axis on which each of the six factors depends
lgs = lambda v: [lg(v[0]), lg(v[1]), lg(v[2]), math.log1p((v[0] / U) ** 2), math.log1p(4 * (v[1] / U) ** 3), math.log(2 + 3 * (v[0] / U) ** 2)]
def exclude(lo, hi, dep=0):   # when no half-space is false on the whole box, the box is cut for the half-space that is most false at its middle, along the axis that moves it most (before: for the one nearest to false, which could be one in t alone, for ever)
    a, b = lgs(lo), lgs(hi); best = None; b0 = None; mi = [(x + y) / 2 for x, y in zip(a, b)]
    for m, (c, w, r) in enumerate(HP):
        n_ = sum(abs(e) for e in w[2]); s = (r - sum(e * (y if e > 0 else x) for e, x, y in zip(w[2], a, b))) / n_; sm = (r - sum(e * x for e, x in zip(w[2], mi))) / n_
        if b0 is None or sm > b0[0]: b0 = (sm, m)
        if s > 1e-13 and (best is None or (m < len(F_) or m in used, s) > best[0]): best = ((m < len(F_) or m in used, s), m)
    if best is not None and out1(HP[best[1]][1], lo, hi): used[best[1]] = used.get(best[1], 0) + 1; stat['no'] += 1; return '.no'
    if dep >= 120 or stat['split'] > 200000: say('REGION NOT EXCLUDED', [v / U for v in lo], [v / U for v in hi], np.round(WC.masses(i, j, k, [(x + y) / 2 / U for x, y in zip(lo, hi)]), 6), 'middle %.3g' % b0[0]); sys.exit(6)
    e_ = HP[b0[1]][1][2]; ct = [0., 0., 0.]
    for q in range(6): ct[AX[q]] += abs(e_[q]) * (b[q] - a[q])
    m = max(range(3), key=lambda q: ct[q] if hi[q] - lo[q] >= 4 else -1.); v = (lo[m] + hi[m]) // 2; stat['split'] += 1; h2, l2 = list(hi), list(lo); h2[m] = v; l2[m] = v; return ('nd', m, v, exclude(lo, h2, dep + 1), exclude(l2, hi, dep + 1))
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
tp = top(tr); hs = lambda h: '⟨nat_lit %d, nat_lit %d, (%d, %d, %d)⟩' % (h[0], h[1], *h[2]); ll = lambda c: '[%s]' % ', '.join('[%s]' % ', '.join(map(str, x)) for x in c); ns = 'FWSU.UZ.' + ID
WL_ = walltext('FWSU.%s.C' % SF, OPN, v3, GMN, GMX, U) if GMN or GMX else []; M = ['import FWSU.UZ.U' + ID] + (['import FWSU.WallG'] if WL_ else []) + ['', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '', '/-! # FWSU.UZ.V%s (k2bFold1, generated by flat_cell_v1.py / flat_cover_v1.py): the closed cell %s%s lies in the masses of the %d boxes of one zero in the flat chart of the escape surface S(%d;%d,%d) -/' % (ID, CELL, ' with m3 at most 264' if z.get('cap') else '', len(CB), i, j, k), '', 'namespace ' + ns, '', 'open FWSG FWSU FWSU.Z FWSU.K FWSU.X Set UTRS0M GBC127A1.TP NKTube NKTube.DC10', '', 'noncomputable section', '',
     '/-- the closed cell %s of the grid 251/125, no margin%s%s -/' % (CELL, ', and m3 at most 264' if z.get('cap') else '', (', and the walls ' + z['half']) if (z.get('half') or '-') not in ('-', '') else ''), 'def A : List Hs := [%s]' % ', '.join(hs(h) for h in A), '/-- bounds of mass ratios on the cell -/', 'def D : List Hs := [%s]' % ', '.join(hs(prod(HP[m][0])) for m in D), '/-- no box is open -/', 'def O : List (FWSG.Tree.V3 × FWSG.Tree.V3) := [%s]' % ', '.join('(%s, %s)' % (v3(l_), v3(h_)) for l_, h_ in OPN), ''] + WL_
M += ['def tr%d : FWSG.Tree.Tr := %s' % (n, s) for n, s in enumerate(defs)] + ['/-- the cuts -/', 'def tr : FWSG.Tree.Tr := ' + tp, '', '/-- **the closed cell lies in the masses of the boxes** -/', 'theorem cov : Rg A ∩ {ρ | CD.FM FWSU.%s.C ρ} ⊆ M ∪ ⋃ b ∈ O, OB FWSU.%s.C b :=' % (SF, SF), '  cover (C := FWSU.%s.C) (D := D) (lo := %s) (hi := %s) (nH := %d) (na := %d) (nb := %d) (nc := %d) (nd := %d)' % (SF, v3(LO), v3(HI), nH, na, nb, nc, nd), '    (cb := %s)' % ll(cb), '    (cd := %s) (tr := tr)' % ll([HP[m][0] for m in D]), '    fit (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)', '',
      '/-- **one zero over the whole closed cell**: closed, open at its zeros, exactly one chart zero over every mass, the kill at every zero -/', 'theorem cell : RecX Kd (Rg A) (Zs ∩ Prod.fst ⁻¹\' Rg A) := cell_rec rx cov', 'open GBC127A1.TP NKTube NKTube.DC10 in', '/-- the same for the states -/', 'theorem cell_facts : TubeFacts (RecX.tube Kd (Rg A) (Zs ∩ Prod.fst ⁻¹\' Rg A)) (Rg A) := cell.facts.1', 'open GBC127A1.TP NKTube NKTube.DC10 in', 'theorem cell_kill : ∀ y ∈ RecX.tube Kd (Rg A) (Zs ∩ Prod.fst ⁻¹\' Rg A), Z10 y.1 y.2 → TriHoldQ y := cell.facts.2.2.2', '', 'end', '', 'end ' + ns, '', '#print axioms %s.cov' % ns, '#print axioms %s.cell' % ns, '#print axioms %s.cell_facts' % ns, '#print axioms %s.cell_kill' % ns, '']
if WL_: M = [m.replace("⁻¹' Rg A", "⁻¹' (Rg A)").replace('(Rg A)', '(Rg A ∩ W)').replace('cell_rec rx cov', 'cell_recW rx cov hW hF hO') if m.startswith('theorem cell') else m.replace('**one zero over the whole closed cell**', '**one zero over the closed cell up to the wall**') for m in M]
open('%sUZ/V%s.lean' % (F, ID), 'w').write('\n'.join(M)); open(OUT + '/build.txt', 'a').write('FWSU.UZ.V%s\t17\n' % ID); say('COVER boxes', stat['lf'], 'cuts', stat['nd'], 'parts outside', stat['no'], 'cut again there', stat['split'], 'half-spaces', len(A), 'ratio bounds', len(D)); say('SOURCES DONE')
hse = lambda h: '⟨nat_lit %d, nat_lit %d, (%d, %d, %d)⟩' % (h[0], h[1], *h[2]); b1_ = wallnum(PLB, -1)[0]; b2_ = wallnum(PTB, 1)[0] if PTB else None; SE = 'FWSE.%s.C' % SF; WT = 'FWSE.X.GGe %s (%d)' % (SE, b1_) + (' ∩ FWSE.X.GLe %s (%d)' % (SE, b2_) if PTB else '')
XL = ['import FWSU.ToE', 'import FWSU.UZ.V' + ID, '', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '', '/-! # FWSU.UZ.X%s (k2bFold1, generated by flat_cover_v1e.py of the chart (t, p, V)): ONE ZERO OVER THE CLOSED CELL %s%s WITH LAW VALUE g = (m_j m_k)^(3/2) / (m_i (m_j + m_k)^2) >= %s%s, S(%d;%d,%d), as a record of the library FWSE: `cell` (closed, open at its zeros, exactly one chart zero over every mass, the kill at every zero), `cell_facts`, `cell_kill`; standard axioms only -/' % (ID, CELL, ' with m3 at most 264' if z.get('cap') else '', PLB, ' and <= ' + PTB if PTB else '', i, j, k), '', 'namespace FWSU.EX.' + ID, '', 'open FWSG FWSE FWSE.Z FWSE.K FWSE.X Set', '', 'noncomputable section', '',
      '/-- the closed cell of the grid 251/125 -/', 'def A : List Hs := [%s]' % ', '.join(hse(h) for h in A), '/-- the plane%s parallel to the escape surface (as an inequality in the masses: FWSE.X.mem_GGe) -/' % ('s' if PTB else ''), 'def W : Set (Fin 3 → ℝ) := ' + WT, 'def Kd : KD := kZ %s.σ' % SE, '/-- the chart zeros (unknowns of the chart `Z_l`) -/', 'def Zs : Set ((Fin 3 → ℝ) × (ℕ → ℂ)) := %s.Zs' % ns, '',
      '/-- the region is the one of the record in the chart -/', 'theorem reg : FWSU.Z.Rg %s.A ∩ %s.W = Rg A ∩ W := by' % (ns, ns), '  show FWSU.Z.Rg %s.A ∩ %s = FWSE.Z.Rg (%s.A.map FWSU.E.hsE) ∩ %s' % (ns, ('(FWSU.X.LGe ⟨%s.σ⟩ (%d) ∩ FWSU.X.LLe ⟨%s.σ⟩ (%d))' % (SE, b1_, SE, b2_)) if PTB else 'FWSU.X.LGe ⟨%s.σ⟩ (%d)' % (SE, b1_), ns, ('(FWSE.X.GGe ⟨%s.σ⟩ (%d) ∩ FWSE.X.GLe ⟨%s.σ⟩ (%d))' % (SE, b1_, SE, b2_)) if PTB else 'FWSE.X.GGe ⟨%s.σ⟩ (%d)' % (SE, b1_)), '  rw [FWSU.E.rgE, FWSU.E.lgeE%s]' % (', FWSU.E.lleE' if PTB else ''), '',
      '/-- **one zero over the closed cell beyond the plane** -/', "theorem cell : RecX Kd (Rg A ∩ W) (Zs ∩ Prod.fst ⁻¹' (Rg A ∩ W)) :=", '  FWSU.E.cellE%s (σ := %s.σ) (A := %s.A) rfl %s.cell' % ('2' if PTB else '', SE, ns, ns), 'open GBC127A1.TP NKTube NKTube.DC10 in', '/-- the same for the states -/', "theorem cell_facts : TubeFacts (RecX.tube Kd (Rg A ∩ W) (Zs ∩ Prod.fst ⁻¹' (Rg A ∩ W))) (Rg A ∩ W) := cell.facts.1", 'open GBC127A1.TP NKTube NKTube.DC10 in', "theorem cell_kill : ∀ y ∈ RecX.tube Kd (Rg A ∩ W) (Zs ∩ Prod.fst ⁻¹' (Rg A ∩ W)), Z10 y.1 y.2 → TriHoldQ y := cell.facts.2.2.2", '', 'end', '', 'end FWSU.EX.' + ID, '', '#print axioms FWSU.EX.%s.cell' % ID, '#print axioms FWSU.EX.%s.cell_facts' % ID, '#print axioms FWSU.EX.%s.cell_kill' % ID, '']
open('%sUZ/X%s.lean' % (F, ID), 'w').write('\n'.join(XL)); open(OUT + '/build.txt', 'a').write('FWSU.UZ.X%s\t18\n' % ID)
