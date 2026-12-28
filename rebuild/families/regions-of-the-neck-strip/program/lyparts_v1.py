#!/usr/bin/env python3

import math
Q = 1 << 96
QQ = Q * Q

def up(n):
    s = math.isqrt(n)
    return s if s * s == n else s + 1

def load(path):
    out = {}
    ix = None
    for ln in open(path):
        w = ln.rstrip('\n').split('\t')
        if ix is None:
            assert w[0].endswith('tag')
            ix = {('tag' if i == 0 else x): i for i, x in enumerate(w)}
            continue
        g = lambda k: int(w[ix[k]])

        def aff(p):
            c = [(g('%s_%s_re' % (p, k)), g('%s_%s_im' % (p, k))) for k in 'ABCEF']
            return dict(c=c, n=[up(x[0] ** 2 + x[1] ** 2) for x in c[1:]])
        G = []
        for j in range(8):
            gg = (Q, 0) if j == 3 else (g('G%d_re' % j), g('G%d_im' % j))
            G.append((gg, up(gg[0] ** 2 + gg[1] ** 2)))
        out[w[0]] = dict(tag=w[0], Q=aff('Q'), eps=g('eps'), K=[aff('M' if j == 3 else 'K%d' % j) for j in range(8)], G=G, s=[0 if j == 3 else g('s%d' % j) for j in range(8)])
    return out

def ctr(x, TC):
    a, b, c, d, f = x['c']
    return tuple(a[i] * QQ + (b[i] * TC[0] + c[i] * TC[1] + d[i] * TC[2]) * Q + f[i] * (TC[0] * TC[0]) for i in range(2))

def rad(x, TC, TH):
    nb, nc, nd, nf = x['n']
    return (nb * TH[0] + nc * TH[1] + nd * TH[2]) * Q + nf * (TH[0] * TH[0] + 2 * abs(TC[0]) * TH[0])

def disc(x, g, s, TC, TH, e, W):

    c = ctr(x, TC)
    (gr, gi), ng = g
    num = (c[0] + (gr * e[0] - gi * e[1]) * Q, c[1] + (gr * e[1] + gi * e[0]) * Q)
    D = [(2 * v + QQ) // (2 * QQ) for v in num]
    d2 = (num[0] - D[0] * QQ) ** 2 + (num[1] - D[1] * QQ) ** 2
    rr = rad(x, TC, TH) + ng * W * Q + (3 * s + 1) // 2 * QQ
    R = -(-(rr + up(d2)) // QQ)
    assert 0 <= R * QQ - rr and d2 <= (R * QQ - rr) ** 2
    return (D[0], D[1], R)

def csqrt(a, b):
    m = math.isqrt(a * a + b * b)
    re = math.isqrt(max(m + a, 0) // 2)
    im = math.isqrt(max(m - a, 0) // 2)
    return (re, im if b >= 0 else -im)

def loc2(x, eps, TC, TH):
    c = ctr(x, TC)
    tot = rad(x, TC, TH) + (3 * eps + 1) // 2 * QQ
    e = csqrt(c[0] // Q, c[1] // Q)
    N = math.isqrt(e[0] ** 2 + e[1] ** 2)
    if N == 0:
        return None
    d = (c[0] - (e[0] * e[0] - e[1] * e[1]) * Q, c[1] - (e[0] * e[1] + e[1] * e[0]) * Q)
    d2 = d[0] ** 2 + d[1] ** 2
    W = -(-(tot + up(d2)) // (N * Q))
    r = W * N * Q - tot
    assert 0 < N and N * N <= e[0] ** 2 + e[1] ** 2 and 0 <= r and d2 <= r * r
    return e, N, W

def loc0(x, eps, TC, TH):
    c = ctr(x, TC)
    tot = rad(x, TC, TH) + (3 * eps + 1) // 2 * QQ
    d2 = c[0] ** 2 + c[1] ** 2
    W = up(-(-(tot + up(d2)) // Q))
    r = W * W * Q - tot
    assert 0 <= r and d2 <= r * r
    return W

def parts(ly, TC, TH):

    W0 = loc0(ly['Q'], ly['eps'], TC, TH)
    two = loc2(ly['Q'], ly['eps'], TC, TH)
    if two is not None and 5 * two[2] <= 3 * W0:
        e, N, W = two
        es = [e, (-e[0], -e[1])]
    else:
        es, N, W = [(0, 0)], None, W0
    out = []
    for e in es:
        ds = [disc(ly['K'][j], ly['G'][j], ly['s'][j], TC, TH, e, W) for j in range(8)]
        out.append(dict(e=e, W=W, hF=ds[2:8], U=ds[0]))
    return N, out

def cost(ly, TC, TH):
    N, ps = parts(ly, TC, TH)
    return max(x[2] for p in ps for x in p['hF'] + [p['U']])

def halves(box, k):
    TC, TH = list(box[0]), list(box[1])
    h = (TH[k] + 1) // 2
    lo, hi = (list(TC), list(TH)), (list(TC), list(TH))
    lo[0][k], lo[1][k] = TC[k] - TH[k] + h, h
    hi[0][k], hi[1][k] = TC[k] + TH[k] - h, h
    return lo, hi

def nodes(ly, box, split=(), rmax=None, dmax=0, path=''):

    TC, TH = list(box[0]), list(box[1])
    if path in split or (rmax is not None and len(path) < dmax and cost(ly, TC, TH) > rmax):
        best = min(range(3), key=lambda k: (max(cost(ly, *b) for b in halves((TC, TH), k)) if TH[k] > 1 else Q * Q))
        lo, hi = halves((TC, TH), best)
        return nodes(ly, lo, split, rmax, dmax, path + '0') + nodes(ly, hi, split, rmax, dmax, path + '1')
    N, ps = parts(ly, TC, TH)
    return [(path, (TC, TH), N, ps)]

def zl(v):
    return ', '.join('(%d : ℤ)' % x for x in v)

def nl(v):
    return ', '.join('(%d : ℕ)' % x for x in v)

def key_lines(loc, U, ezd, ezs, ezx, zlit, divr):

    ua, uc, ur = U
    fd = lambda ks: ' '.join('(UREC.PairKey.fD 96 hF_%d %d)' % (loc, k_) for k_ in ks)
    cell = '(ivMem_of_cellBase (by decide) ⟨hLN_%d P hR hT, hR.2.1, hR.2.2⟩)' % loc
    triv = '[] (fun _ _ _ _ _ _ _ j => by rw [List.getD_eq_default _ _ (by simp)]; trivial)'
    d = lambda ks: ' '.join('((dF_%d P hT u2 u3 X hz).1 %d (by norm_num))' % (loc, k_) for k_ in ks)
    ty = 'UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR)'
    L = ['noncomputable def lfk_%d : %s UREC.KeyU.kapU := UREC.KeyU.LeafWZK.ofLeafWZ0 leaf_%d' % (loc, ty, loc)]
    if ezd:
        L += ['noncomputable def ezd_%d : List (Option DZ) := [%s]' % (loc, ', '.join(zlit(Z) for Z in ezd)),
              'theorem hid_%d : inclAll (UREC.LNNT.KeyNTep.degNT (ivOf CSc HSc) %s (ofBase 96 (%d) (%d) %d)) ezd_%d = true := by decide +kernel' % (loc, fd((0, 1, 3)), ua, uc, ur, loc),
              'noncomputable def lfd_%d : %s UREC.KeyDeg.kapD :=' % (loc, ty),
              '  UREC.KeyDeg.LeafWZK.ofKU lfk_%d ezd_%d (fun P hR hT u2 u3 X hz => UREC.KeyU.blockEncZ hid_%d (degNT_disc (by decide +kernel) %s %s (dF_%d P hT u2 u3 X hz).2))' % (loc, loc, loc, cell, d((0, 1, 3)), loc)]
    else:
        L += ['noncomputable def lfd_%d : %s UREC.KeyDeg.kapD :=' % (loc, ty), '  UREC.KeyDeg.LeafWZK.ofKU lfk_%d %s' % (loc, triv)]
    if ezs:
        L += ['noncomputable def ezs_%d : List (Option DZ) := [%s]' % (loc, ', '.join(zlit(Z) for Z in ezs)),
              'theorem his_%d : inclAll (%s (ivOf CSc HSc) %s) ezs_%d = true := by decide +kernel' % (loc, 'K1RK.KeyDivR.sesNTLr' if divr else 'UREC.LNNT.KeyNTep.sesNTL', fd(range(5)), loc),
              'noncomputable def lfs_%d : %s UREC.KeyDS.kapDS :=' % (loc, ty),
              '  UREC.KeyDS.LeafWZK.ofKD lfd_%d ezs_%d (fun P hR hT u2 u3 X hz => UREC.KeyU.blockEncZ his_%d (%s (by decide +kernel) %s %s))' % (
                  loc, loc, loc, 'SM1K.SesR.sesNTr_disc' if divr else 'sesNT_disc', cell, d(range(5)))]
    else:
        L += ['noncomputable def lfs_%d : %s UREC.KeyDS.kapDS :=' % (loc, ty), '  UREC.KeyDS.LeafWZK.ofKD lfd_%d %s' % (loc, triv)]
    if ezx:
        L += ['noncomputable def ezx_%d : List (Option DZ) := [%s]' % (loc, ', '.join(zlit(Z) for Z in ezx)),
              'theorem hix_%d : inclAll (UREC.LNNT.KeyNTep.degXNT (ivOf CSc HSc) %s) ezx_%d = true := by decide +kernel' % (loc, fd((0, 1, 2, 4)), loc),
              'noncomputable def lfx_%d : %s UREC.KeyDX.kapDX :=' % (loc, ty),
              '  UREC.KeyDX.LeafWZK.ofKX lfs_%d ezx_%d (fun P hR hT u2 u3 X hz => UREC.KeyU.blockEncZ hix_%d (degXNT_disc (by decide +kernel) %s %s))' % (loc, loc, loc, cell, d((0, 1, 2, 4)))]
    else:
        L += ['noncomputable def lfx_%d : %s UREC.KeyDX.kapDX :=' % (loc, ty), '  UREC.KeyDX.LeafWZK.ofKX lfs_%d %s' % (loc, triv)]
    return L

def part_lines(loc, cls, box, p, ezd, ezs, ezx, zlit, divr):

    U = p['U']
    return ['/-! part %d -/' % loc,
            'noncomputable abbrev TC_%d : List ℤ := [%s]' % (loc, zl(box[0])), 'noncomputable abbrev TH_%d : List ℕ := [%s]' % (loc, nl(box[1])),
            'theorem hLNH_%d : UREC.PinNT.boxLNofNTB 96 CSR HSR TC_%d TH_%d CSc HSc = true := by decide +kernel' % (loc, loc, loc),
            'theorem hLN_%d : ∀ P, NECK1H.Cell.cellBase CSR HSR P → InBox 96 TC_%d TH_%d (UREC.PinNT.ntPins P) → InBox 96 CSc HSc P :=' % (loc, loc, loc),
            '  fun P hR h => UREC.PinNT.inBox_of_ntPins hLNH_%d hR.2.1 hR.2.2 hR.1 h' % loc,
            'noncomputable abbrev hF_%d : List (ℤ × ℤ × ℕ) := [%s]' % (loc, ', '.join('(%d, %d, %d)' % tuple(x) for x in p['hF'][:5])),
            'noncomputable def leaf_%d : UREC.LeafWZ 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) :=' % loc,
            '  SM1K.PairLY.discLeaf %d CSc HSc TC_%d TH_%d hF_%d (%d, %d, %d) (fun P hR h => hLN_%d P hR h)' % (cls, loc, loc, loc, U[0], U[1], U[2], loc),
            'theorem dF_%d : ∀ P, InBox 96 TC_%d TH_%d (UREC.PinNT.ntPins P) → ∀ (u2 u3 : ℂ) (X : D3Sol), leaf_%d.memL P (leaf_%d.zOf P u2 u3 X) →' % (loc, loc, loc, loc, loc),
            '    (∀ k < 5, (UREC.PairKey.fD 96 hF_%d k).mem (lnNTepKind.zOf P u2 u3 X (k + 2))) ∧ (ofBase 96 (%d) (%d) %d).mem (lnNTepKind.zOf P u2 u3 X 0) :=' % (loc, U[0], U[1], U[2]),
            '  fun _ _ _ _ _ hz => hz'] + key_lines(loc, U, ezd, ezs, ezx, zlit, divr) + [
            'noncomputable def p_%d : UREC.LeafWZN 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.KeyDX.kapDX UREC.PinNT.ntPins := UREC.LeafWZN.ofPin lfx_%d TC_%d TH_%d (fun _ _ => Iff.rfl)' % (loc, loc, loc, loc), '']

def pr(p):
    return '(%d, %d)' % tuple(p)

def affn(x):
    return '⟨%s, %s⟩' % (', '.join(pr(p) for p in x['c']), ', '.join(str(n) for n in x['n']))

def gc(p):
    return '((%d : ℂ) + (%d : ℂ) * Complex.I)' % tuple(p)

def aff_expr(x):
    a, b, c, d, f = x['c']
    r = ['((ρ %d : ℝ) : ℂ)' % k for k in range(3)]
    return '(%s + %s * %s + %s * %s + %s * %s + %s * (%s * %s)) / 2 ^ 96' % (gc(a), gc(b), r[0], gc(c), r[1], gc(d), r[2], gc(f), r[0], r[0])

def ly_lines(loc, cls, ns, ly, subs, tree):

    F = [('K%d' % j, ly['K'][j]) for j in range(8)] + [('Q', ly['Q'])]
    L = []
    for nm, x in F:
        L += ['noncomputable def ly%s_%d : AffN := %s' % (nm, loc, affn(x)),
              'theorem ely%s_%d (ρ : Fin 3 → ℝ) : %s = (ly%s_%d).at ρ := at_lit (by castc) (by castc) (by castc) (by castc) (by castc)' % (nm, loc, aff_expr(x), nm, loc)]
    L += ['/-- the two members of the box: w ^ 2 = Q, z j = K j + G j w -/',
          'noncomputable def ly_%d : LYD := ⟨lyQ_%d, %d, [%s], [%s], [%s]⟩' % (loc, loc, ly['eps'], ', '.join('lyK%d_%d' % (j, loc) for j in range(8)),
                                                                          ', '.join('(%s, %d)' % (pr(g[0]), g[1]) for g in ly['G']), ', '.join(str(s) for s in ly['s'])),
          'theorem hlok_%d : (ly_%d).okB = true := by decide +kernel' % (loc, loc),
          'theorem hly_%d : InLYP %sPT.pt ly_%d := by' % (loc, ns, loc),
          '  refine inLYP_of %sPT.pt ly_%d (fun hρ c v D η hb h1 hη => ?_)' % (ns, loc),
          '  refine ⟨RT2PAIR.ChartP.pad (c + η • v) 3 - (lyK3_%d).at _, sq_of (%sLY.sq hρ hb h1 hη) (elyQ_%d _) (by castc) (by rw [elyK3_%d]), fun j hj => ?_⟩' % (loc, ns, loc, loc),
          '  match j, hj with']
    for j in range(8):
        if j == 3:
            L.append('  | 3, _ => exact lin3_of rfl')
        else:
            L.append('  | %d, _ => exact lin_of (%sLY.lin%d hρ hb h1 hη) (elyK%d_%d _) (gz_lit (by castc)) (by castc) (by rw [elyK3_%d])' % (j, ns, j, j, loc, loc))
    L.append('  | k + 8, h => exact absurd h (by omega)')
    ps = [c for s in subs for c in s[4]]
    ty = 'UREC.LeafWZN 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.KeyDX.kapDX UREC.PinNT.ntPins'

    def mem(k):
        return '(List.mem_cons_of_mem _ ' * k + '(List.mem_cons_self ..)' + ')' * k
    L += ['/-- the parts of the box -/', 'noncomputable abbrev lyps_%d : List (%s) := [%s]' % (loc, ty, ', '.join(ps)),
          'noncomputable abbrev bs_%d : List (List ℤ × List ℕ) := [%s]' % (loc, ', '.join('([%s], [%s])' % (zl(s[0]), nl(s[1])) for s in subs)),
          'theorem hcv_%d : UREC.tileCovCB bs_%d (%s) (UREC.dblZ TC_%d) (UREC.dblN TH_%d) = true := by decide +kernel' % (loc, loc, tree, loc, loc)]
    k = 0
    for i, (TC, TH, N, prs, cs) in enumerate(subs):
        L.append('theorem hs_%d_%d {zs : List (%s)} (h : ∀ y ∈ lyps_%d, y ∈ zs) : SubOK ly_%d %d [%s] [%s] zs :=' % (loc, i, ty, loc, loc, cls, zl(TC), nl(TH)))
        ip = lambda q, c: '(isPrt_of hlok_%d rfl (e := %s) (W := %d) (by decide +kernel) %s rfl)' % (loc, pr(q['e']), q['W'], c)
        if N is None:
            L.append('  subOK_one hlok_%d rfl (W := %d) (by decide +kernel) %s (h _ %s)' % (loc, prs[0]['W'], ip(prs[0], cs[0]), mem(k)))
        else:
            L.append('  subOK_two hlok_%d rfl (e := %s) (N := %d) (W := %d) (by decide +kernel) %s %s (h _ %s) (h _ %s)' % (loc, pr(prs[0]['e']), N, prs[0]['W'], ip(prs[0], cs[0]), ip(prs[1], cs[1]), mem(k), mem(k + 1)))
        k += len(cs)
    L += ['/-- **the pair leaf lies in its parts** -/',
          'theorem hprt_%d {zs : List (%s)} (h : ∀ y ∈ lyps_%d, y ∈ zs) : SM1K.Parts.PartK %d lfx_%d zs :=' % (loc, ty, loc, cls, loc),
          '  partK_ly (d := ly_%d) (TC := TC_%d) (TH := TH_%d) (fun _ _ hL => hL) rfl' % (loc, loc, loc),
          '    (fun P hR hL u2 u3 X hz => pairLeaf_ly _ _ _ _ _ _ _ _ _ rfl _ _ _ _ _ _ hly_%d hL hz) bs_%d (UREC.cover_of_tileCovCB hcv_%d)' % (loc, loc, loc),
          '    (by', '      intro b hb', '      simp only [bs_%d, List.mem_cons, List.not_mem_nil, or_false] at hb' % loc, '      rcases hb with %s' % ' | '.join(['rfl'] * len(subs))]
    L += ['      · exact hs_%d_%d h' % (loc, i) for i in range(len(subs) - 1)] + ['      · exact hs_%d_%d h)' % (loc, len(subs) - 1)]
    return L

if __name__ == '__main__':
    import sys
    T = load(sys.argv[1])
    f = lambda v: v / Q
    F = {}
    for ln in open(sys.argv[2]):
        w = ln.rstrip('\n').split('\t')
        if w[0] == 'tag':
            h = {x: i for i, x in enumerate(w)}
            continue
        F[w[0]] = [float(w[h[k]]) for k in ('e_lo', 'e_hi', 's_lo', 's_hi', 'v_lo', 'v_hi')]
    e0, e1 = [float(x) for x in sys.argv[3:5]]
    st = []
    for t, ly in sorted(T.items()):
        b = F[t]
        lo, hi = max(b[0], e0), min(b[1], e1)
        if hi <= lo:
            continue
        rng = [(lo, hi), (b[2], b[3]), (b[4], b[5])]
        TC = [round((x[0] + x[1]) / 2 * Q) for x in rng]
        TH = [round((x[1] - x[0]) / 2 * Q) for x in rng]
        N, ps = parts(ly, TC, TH)
        ab = max(abs(complex(*x[:2])) for x in ps[0]['hF'])
        st.append((f(cost(ly, TC, TH)), t, len(ps), f(ps[0]['W']), abs(complex(*ps[0]['e'])) / Q, ab / Q))
    st.sort()
    print('boxes', len(st), 'two parts', sum(1 for x in st if x[2] == 2))
    for q in (0, len(st) // 4, len(st) // 2, 3 * len(st) // 4, len(st) - 1):
        print('largest radius %.4g  %s parts %d W %.4g |e| %.4g largest centre %.3g' % st[q])
