#!/usr/bin/env python3
"""kzlib3.py: kzlib.py and the class SideM for trees whose leaves carry the full end test (Lean HCLK.MV1: sok_treeM, nz_treeM).
A side is a tree of small theorems: C = cut (HCLK.sok_c<axis>); direct boxes in pieces of at most LIM seconds (HCLK.sok_tree); N = a new certificate inside the old enclosures (HCLK.sok_new); A = the old polynomials as affine ones with a radius
(HCLK.sok_aff); Z = a tree in h' (HCLK.sok_z, HCLK.nz_tree). Every check is a theorem of its own."""
import os, sys, json, math, collections
sys.dont_write_bytecode = True; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, HERE + '/nd'); os.environ['AR'] = 'w'
import gen_kp_v4 as KP
GC, RU, I, leafk = KP.GC, KP.RU, KP.I, KP.leafk; TY = GC.TY; SC = 1 << 80; S64 = 1 << 64; sys.setrecursionlimit(20000)
WA = 1.0; WM, WP, WO = .12, 1.0, .03          # seconds: mass / size box, program box, outside
def fields(D):
    J = lambda x: [int(v) for v in x]; o = J(D['pc']) + J(D['h']) + J(D['cR']) + J(D['cI']) + J(D['rR']) + J(D['rI']) + [int(x) for a in D['V'] for x in a] + [int(x) for a in D['Y'] for x in a] + [int(x) for y in D['Y1'] for a in y for x in a]; assert len(o) == 6 + 44 + 66 + 484 * 4, len(o); return o
def pack(o):
    W = (max(abs(x) for x in o).bit_length() + 2 + 3) // 4 * 4; W = max(84, W); P = 0
    for i, x in enumerate(o): P |= (x + (1 << (W - 1))) << (W * i)
    return W, P
def packW(o, W):
    P = 0
    for i, x in enumerate(o): P |= (x + (1 << (W - 1))) << (W * i)
    return P
b3 = lambda v: '(b3 %s %s %s)' % tuple(I(x) for x in v)
i6 = lambda lo, hi: ' '.join(I(x) for x in list(lo) + list(hi))
FL, FH = [-SC] * 3, [SC] * 3
class Rec:          # a new certificate: sharp and wide record, own coordinates, affine polynomials
    def __init__(s, js, jw):
        a, b = json.loads(js), json.loads(jw); s.o, s.w = fields(a['D']), fields(b['D']); s.s = [int(x) for x in b['D'].get('s', [])]; lo, hi = [int(x) for x in a['chart_box'][0]], [int(x) for x in a['chart_box'][1]]; s.lo, s.hi = lo, hi; assert [int(x) for x in b['chart_box'][0]] == lo and s.o[:6] == s.w[:6], 'boxes'; s.own()
    def own(s):
        lo, hi = s.lo, s.hi; s.pc2, s.h2 = [x // 65536 for x in s.o[:3]], [x // 65536 for x in s.o[3:6]]; assert all(x % 65536 == 0 for x in s.o[:6]) and all(65536 * (p - h) == l and 65536 * (p + h) == u for p, h, l, u in zip(s.pc2, s.h2, lo, hi)), 'own box'
        o = s.o; s.cp = []; rd = lambda x, d: (2 * x + d) // (2 * d)
        for j in range(11):
            e = []
            for a_ in (j, 11 + j):
                c, r = o[6 + a_], o[28 + a_]; V = o[50 + 3 * a_:53 + 3 * a_]; a0 = rd(c, 65536); bb = [rd(v * h, SC) for v, h in zip(V, s.h2)]; t = abs(c - 65536 * a0) * S64 + sum(abs(v * h - SC * b) for v, h, b in zip(V, s.h2, bb)) + r * S64; e.append((a0, *bb, -(-t // SC)))
            s.cp.append(e)
    def poly(s, j, q): return [sum(x * y for x, y in zip(s.cp[j][k][:4], [1., *q])) / S64 for k in (0, 1)]
class RecA(Rec):          # affine record without a certificate (node A)
    def __init__(s, js):
        a = json.loads(js); D = a['D']; J = lambda x: [int(v) for v in x]; lo, hi = J(a['chart_box'][0]), J(a['chart_box'][1]); s.lo, s.hi = lo, hi; s.V = [x for r in D['V'] for x in J(r)]; assert len(s.V) == 66 and a.get('aff') == 1; s.o = J(D['pc']) + J(D['h']) + J(D['cR']) + J(D['cI']) + J(D['rR']) + J(D['rI']) + s.V; s.D = [J(D[k]) for k in ('pc', 'h', 'cR', 'cI', 'rR', 'rI')]; s.own()
class Side:          # printer of one side of a certificate
    def __init__(s, i, sd, X, C, L, ncs, LIM):
        s.i, s.sd, s.X, s.C, s.L, s.nc, s.LIM = i, sd, X, C, L, ncs, LIM; s.defs = []; s.n = 0; s.cnt = collections.Counter(); s.sec = 0.; s.sg = 'true' if sd == 'S' else 'false'; s.used = {}
    def nm(s, p): s.n += 1; return '%s%s%s_%d' % (p, s.sd, s.i, s.n)
    def so(s, co, lo, hi): return 'SO6 %s %s %s %s %s %s %s %s' % (s.X, s.sg, co[0], co[1], co[2], s.C, s.L, i6(lo, hi))
    # ---- direct boxes and cuts: nested ('C', a, c, l, r) | ('L', text, w) | ('N', k, tree) | ('Z', a, n, tree)
    def parse(s, z, lo0=None, hi0=None):
        def go(i, lo, hi):
            if z[i] == 'C':
                a, c = int(z[i + 1]), int(z[i + 2]); assert lo[a] < c < hi[a], 'cut outside'; h1, l2 = list(hi), list(lo); h1[a] = c; l2[a] = c; l, j = go(i + 3, lo, h1); r, j = go(j, l2, hi); return ('C', a, c, l, r), j
            if z[i] in ('N', 'A'): t, j = go(i + 2, FL, FH); return (z[i], int(z[i + 1]), t), j
            if z[i] == 'Z':
                a, n = int(z[i + 1]), int(z[i + 2]); t, j = s.zpar(z, i + 3, [-SC, -n, -n], [SC, n, n]); return ('Z', a, n, t), j
            # one box X | D | L: the text is cut out first, KP reads it as a tree of one box
            e = i + 1
            while e < len(z) and z[e] not in ('C', 'X', 'D', 'L', 'N', 'Z', 'A'): e += 1
            t, w = s.box(z[i:e], lo, hi); return ('L', t, w), e
        t, j = go(0, lo0 or FL, hi0 or FH); assert j == len(z), 'tokens left'; return t
    def box(s, z, lo, hi):
        cnt = collections.Counter()
        if z[0] == 'X': s.cnt['drop'] += 1; return '.drp', .1
        if z[0] == 'D': r, sr, si = [int(x) for x in z[1:4]]; t, j = KP.ntree(z, 4, lo, hi, cnt); assert t[0] == 'f' and j == len(z), 'disc leaf'; s.cnt['disc'] += 1; return '(.dsc %d %s %s %s)' % (r, I(sr), I(si), t[1]), 1.5
        n = [int(x) for x in z[1:30]]; r, v, m0, dr, di = n[:5]; co = n[5:25]; s4 = n[25:29]; assert min(r, v, m0) >= 0, 'sign'; x, j = KP.root(z, 30, lo, hi, cnt); y, j = KP.root(z, j, lo, hi, cnt); assert j == len(z), 'line'; s.cnt['line'] += 1; s.cnt['rcd'] += cnt['record']
        return '(.sqr %d %d %d %s %s [%s] [%s] %s %s %s)' % (r, v, m0, I(dr), I(di), ', '.join(map(I, co[0::2])), ', '.join(map(I, co[1::2])), ' '.join(map(I, s4)), x, y), 1.8 + 3 * cnt['record'] + (.8 if '.pair' in x + y or '.face' in x + y or '.cross' in x + y else 0)
    def zpar(s, z, i, lo, hi):          # tree in (q_a, x, y)
        AX = {'c': 0, 'x': 1, 'y': 2}; OU = {'b-': 0, 'b+': 1, 'c-': 2, 'c+': 3}
        if z[i] in AX:
            a, c = AX[z[i]], int(z[i + 1]); assert lo[a] < c < hi[a], 'z cut outside'; h1, l2 = list(hi), list(lo); h1[a] = c; l2[a] = c; l, j = s.zpar(z, i + 2, lo, h1); r, j = s.zpar(z, j, l2, hi); return ('c', a, c, l, r, l[-1] + r[-1]), j
        if z[i] in OU: s.cnt['out'] += 1; return ('o', OU[z[i]], int(z[i + 1]), WO), i + 2
        assert z[i] == 'F', z[i]; e = i + 1; STOP = ('c', 'x', 'y', 'b-', 'b+', 'c-', 'c+', 'F', 'C', 'X', 'D', 'L', 'N', 'Z', 'A')
        while e < len(z) and z[e] not in STOP: e += 1
        cnt = collections.Counter(); k, t, j = leafk(z[i + 1:e], 0, lo, hi, 3, cnt); assert j == e - i - 1, ('z rule', j, e - i - 1); p = '.pair' in t or '.face' in t or '.cross' in t; s.cnt['zprog' if p else 'zmass'] += 1; return ('f', t, (list(lo), list(hi)), WP if p else WM), e
    def wt(s, t): return t[2] if t[0] == 'L' else 1e9 if t[0] in 'NZA' else s.wt(t[3]) + s.wt(t[4])
    def dtxt(s, t): return t[1] if t[0] == 'L' else '(.cut %d %s %s %s)' % (t[1], I(t[2]), s.dtxt(t[3]), s.dtxt(t[4]))
    def emit(s, t, co, lo, hi):          # -> term of type SO6 .. lo hi
        if t[0] in 'LC' and s.wt(t) <= s.LIM or t[0] == 'L':
            q = s.nm('r'); w = s.wt(t); s.sec += w; s.defs.append(('H', w, 'theorem %s : %s :=\n  sok_tree arZ pt5 %s (t := %s) (by decide +kernel)' % (q, s.so(co, lo, hi), co[3], s.dtxt(t)))); return q
        if t[0] == 'C':
            h1, l2 = list(hi), list(lo); h1[t[1]] = t[2]; l2[t[1]] = t[2]; return '(sok_c%d %s %s %s)' % (t[1], I(t[2]), s.emit(t[3], co, lo, h1), s.emit(t[4], co, l2, hi))
        if t[0] == 'N': return s.new(t, co, lo, hi)
        if t[0] == 'A': return s.aff(t, co, lo, hi)
        return s.zed(t, co)
    def new(s, t, co, lo, hi):
        R = Rec(*s.nc[(s.sd, t[1])]); k = '%s%s_%d' % (s.sd, s.i, t[1]); W = max((max(abs(x) for x in R.o + R.w).bit_length() + 5) // 4 * 4, 84); P, Pw = packW(R.o, W), packW(R.w, W); Ww = W; assert Pw >= P; X = s.X; lh = '%s %s' % (b3(R.lo), b3(R.hi)); s.cnt['new'] += 1; s.sec += 3.2; Z = '(DofP 3 11 %d %s.Fp P%s)' % (W, X, k); Zw = '(DofP 3 11 %d %s.Fp Pw%s)' % (Ww, X, k); s.chk(co, lo, hi, R)
        D_ = lambda x: s.defs.append(('D', .02, x)); H_ = lambda w, x: s.defs.append(('H', w, x))
        D_('noncomputable def P%s : Nat := nat_lit 0x%x' % (k, P)); D_('noncomputable def Pw%s : Nat := Nat.add P%s (nat_lit 0x%x)' % (k, k, Pw - P)); H_(.8, 'theorem c%s : Crt %s %s := crt_of vb (L := mkL %s) (brT := .cst 1208925819614629174706176 0) (by decide +kernel)' % (k, X, Z, lh))
        if R.s: assert len(R.s) == 22 and all(0 < x < 1 << 128 for x in R.s); H_(.8, 'theorem w%s : Uq %s %s := uq_pack (S := nat_lit 0x%x) vb (by decide +kernel)' % (k, X, Zw, sum(x << 128 * b for b, x in enumerate(R.s))))
        else: H_(.8, 'theorem w%s : Uq %s %s := (crt_of vb (L := mkL %s) (brT := .cst 1208925819614629174706176 0) (by decide +kernel)).uq' % (k, X, Zw, lh))
        s.own(k, R); H_(1.2, 'theorem i%s : newB %s %s %s %s %s %s %s %s %s = true := by decide +kernel' % (k, Zw, Z, co[0], co[1], co[2], b3(lo), b3(hi), b3(R.lo), b3(R.hi))); s.ownchk(k, R, Z, H_)
        g = s.emit(t[2], ('pc' + k, 'h' + k, 'cp' + k, 'l' + k, R), FL, FH); q = s.nm('n')
        s.defs.append(('J', .02, 'theorem %s : %s :=\n  sok_newU (l := %s) (h\' := %s) w%s c%s %s i%s (sor_poly c%s (pc2 := pc%s) (h2 := h%s) (cps := cp%s) o%s f%s %s)' % (q, s.so(co, lo, hi), b3(R.lo), b3(R.hi), k, k, co[3], k, k, k, k, k, k, k, g))); return q
    def own(s, k, R):          # coordinates of the box and affine polynomials
        for x in ('noncomputable def pc%s : List ℤ := [%s]' % (k, ', '.join(map(str, R.pc2))), 'noncomputable def h%s : List ℤ := [%s]' % (k, ', '.join(map(str, R.h2))), 'noncomputable def cp%s : List KL2.CP := [%s]' % (k, ',\n  '.join('affCP %s %d %d' % (' '.join(I(x) for x in e[0][:4] + e[1][:4]), e[0][4], e[1][4]) for e in R.cp)), 'theorem l%s : lenN 11 cp%s = true := by decide +kernel' % (k, k)): s.defs.append(('D', .02, x))
    def ownchk(s, k, R, Z, H_):
        l, h = b3(R.lo), b3(R.hi); H_(.05, 'theorem o%s : %s = true := by decide +kernel' % (k, 'andB (ownB %s pc%s h%s %s %s 0) (andB (ownB %s pc%s h%s %s %s 1) (ownB %s pc%s h%s %s %s 2))' % ((Z, k, k, l, h) * 3))); H_(.2, 'theorem f%s : affB %s h%s cp%s = true := by decide +kernel' % (k, Z, k, k))
    def aff(s, t, co, lo, hi):          # node A
        R = RecA(s.nc[(s.sd, t[1])][0]); k = '%s%s_%d' % (s.sd, s.i, t[1]); s.chk(co, lo, hi, R); s.cnt['aff'] += 1; s.sec += WA; li = lambda x: '[%s]' % ', '.join(map(str, x))
        H_ = lambda w, x: s.defs.append(('H', w, x)); s.defs.append(('D', .02, 'noncomputable def A%s : KDataT := affD %s' % (k, ' '.join(li(x) for x in R.D + [R.V])))); s.own(k, R); H_(.8, 'theorem i%s : affN A%s %s %s %s %s %s %s %s = true := by decide +kernel' % (k, k, co[0], co[1], co[2], b3(lo), b3(hi), b3(R.lo), b3(R.hi))); s.ownchk(k, R, 'A' + k, H_)
        g = s.emit(t[2], ('pc' + k, 'h' + k, 'cp' + k, 'l' + k, R), FL, FH); q = s.nm('n')
        s.defs.append(('J', .02, 'theorem %s : %s :=\n  sok_aff (l := %s) (h\' := %s) (D := A%s) rfl rfl %s i%s (pc2 := pc%s) (h2 := h%s) (cps2 := cp%s) o%s f%s %s' % (q, s.so(co, lo, hi), b3(R.lo), b3(R.hi), k, co[3], k, k, k, k, k, k, g))); return q
    def chk(s, co, lo, hi, R):          # HCLK.ovB in whole numbers
        pc, h = co[5] if len(co) > 5 else (co[4].pc2, co[4].h2)
        for a in range(3): assert h[a] >= 0 and R.lo[a] * SC <= 65536 * (pc[a] * SC + h[a] * lo[a]) and 65536 * (pc[a] * SC + h[a] * hi[a]) <= R.hi[a] * SC, 'box of the new certificate too small'
    def zed(s, t, co):
        R = co[4]; a, n = t[1], t[2]; b, c = (1 if a == 0 else 0), (1 if a == 2 else 2); cr = lambda j, u: 65536 * R.cp[j][0][u]; ci = lambda j, u: 65536 * R.cp[j][1][u]; rR, rI = 65536 * R.cp[2][0][4], 65536 * R.cp[2][1][4]; a1, a2, b1, b2 = cr(2, b + 1), cr(2, c + 1), ci(2, b + 1), ci(2, c + 1); det = a1 * b2 - a2 * b1; S2 = SC * SC; rd = lambda x: ((2 * x * S2 + det) // (2 * det) if det > 0 else (-2 * x * S2 - det) // (-2 * det)); p = [rd(b2), rd(-a2), rd(-b1), rd(a1)]
        er = lambda a1, a2, b1, b2, p, q: -(-(abs(p * a1 + q * b1 - S2) * SC + abs(p * a2 + q * b2) * SC + (abs(p) * rR + abs(q) * rI) * SC) // S2); eb, ec = er(a1, a2, b1, b2, p[0], p[1]), er(a2, a1, b2, b1, p[2], p[3])
        # size of h'
        A = sum(abs(cr(2, u)) for u in range(4)) + rR; B = sum(abs(ci(2, u)) for u in range(4)) + rI; assert (A * SC) ** 2 + (B * SC) ** 2 <= n ** 4, 'size of h'; k = s.nm('Z'); s.cnt['Z'] += 1; s.sec += .3
        for x in ('noncomputable def %s : ZD := ⟨%d, %d, %d, %d, %s, %d, %d⟩' % (k, a, b, c, n, ', '.join(map(str, p)), eb, ec), 'theorem a%s : isAff %s = true := by decide +kernel' % (k, co[2]), 'theorem z%s : zdB %s %s = true := by decide +kernel' % (k, co[2], k)): s.defs.append(('D', .05, x))
        L = [[cr(2, u) / SC + 1j * ci(2, u) / SC for u in range(4)]][0]; dt = det / SC / SC
        def sval(bx):          # value of s at the centre of a leaf
            lo, hi = bx; m = [(x + y) / 2 / SC for x, y in zip(lo, hi)]; h_ = complex(m[1], m[2]); Z = h_ * h_ - L[0] - L[a + 1] * m[0]; q = [0.] * 3; q[a] = m[0]; q[b] = (b2 / SC * Z.real - a2 / SC * Z.imag) / dt; q[c] = (-b1 / SC * Z.real + a1 / SC * Z.imag) / dt; u, v = R.poly(3, q), R.poly(4, q); z = complex(*u) + complex(*v) * h_; return int(z.real * SC), int(z.imag * SC)
        def tx(u): return '(.cut %d %s %s %s)' % (u[1], I(u[2]), tx(u[3]), tx(u[4])) if u[0] == 'c' else '(.out %d %s)' % (u[1], I(u[2])) if u[0] == 'o' else '(.fin %s %s)' % (' '.join(I(x) for x in sval(u[2])), u[1])
        def go(u, lo, hi):
            if u[-1] <= s.LIM or u[0] != 'c': q = s.nm('z'); s.sec += u[-1]; s.defs.append(('H', u[-1], 'theorem %s : NZ %s %s %s %s %s %s %s %s %s %s :=\n  nz_tree arZ pt5 a%s z%s %s _ _ (by decide +kernel)' % (q, s.X, s.sg, co[0], co[1], co[2], s.C, s.L, k, b3(lo), b3(hi), k, k, tx(u)))); return q
            h1, l2 = list(hi), list(lo); h1[u[1]] = u[2]; l2[u[1]] = u[2]; return '(nzc%d %s %s %s)' % (u[1], I(u[2]), go(u[3], lo, h1), go(u[4], l2, hi))
        g = go(t[3], [-SC, -n, -n], [SC, n, n]); return '(sok_z a%s (by decide +kernel) z%s %s)' % (k, k, g)
import kt_libG as KG
class SideM(Side):
    def lfm(s, z, i):
        c = collections.Counter(); k = z[i]; ST = ('c', 'x', 'y', 'b-', 'b+', 'c-', 'c+', 'F', 'C', 'X', 'D', 'L', 'N', 'Z', 'A', '|')
        if k in ('d', 'Z', 'm', 'z'): e = i + {'d': 5, 'Z': 4, 'm': 3, 'z': 3}[k]
        else:
            e = i + 5 if k in ('y', 'h') else i + 1
            while e < len(z) and z[e] not in ST: e += 1
        t, j = KG.leaf(z[i:e], 0, c); assert j == e - i, ('leaf', k, j, e - i); j = e; p = '.pair' in t or '.face' in t or '.cross' in t; s.cnt['Mprog' if p else 'Mmass'] += 1; return t, j, (1.2 if t.startswith('(.inr') else WP if p else WM)
    def parse(s, z, lo0=None, hi0=None):
        def go(i, lo, hi):
            if z[i] == 'C':
                a, c = int(z[i + 1]), int(z[i + 2]); assert lo[a] < c < hi[a], 'cut outside'; h1, l2 = list(hi), list(lo); h1[a] = c; l2[a] = c; l, j = go(i + 3, lo, h1); r, j = go(j, l2, hi); return ('C', a, c, l, r), j
            if z[i] in ('N', 'A'): t, j = go(i + 2, FL, FH); return (z[i], int(z[i + 1]), t), j
            if z[i] == 'Z': a, n = int(z[i + 1]), int(z[i + 2]); t, j = s.zpar(z, i + 3, [-SC, -n, -n], [SC, n, n]); return ('Z', a, n, t), j
            if z[i] == 'X': s.cnt['drop'] += 1; return ('L', '.drp', .1), i + 1
            if z[i] == 'D': r, sr, si = [int(x) for x in z[i + 1:i + 4]]; assert z[i + 4] == '|', 'disc'; t, j, w = s.lfm(z, i + 5); s.cnt['disc'] += 1; return ('L', '(.dsc %d %s %s %s)' % (r, I(sr), I(si), t), .5 + w), j
            assert z[i] == 'L', z[i]; n = [int(x) for x in z[i + 1:i + 30]]; r, v, m0, dr, di = n[:5]; co = n[5:25]; s4 = n[25:29]; assert min(r, v, m0) >= 0 and z[i + 30] == '|', 'line'; x, j, w1 = s.lfm(z, i + 31); assert z[j] == '|', 'line 2'; y, j, w2 = s.lfm(z, j + 1); s.cnt['line'] += 1
            return ('L', '(.sqr %d %d %d %s %s [%s] [%s] %s (.dir %s) (.dir %s))' % (r, v, m0, I(dr), I(di), ', '.join(map(I, co[0::2])), ', '.join(map(I, co[1::2])), ' '.join(map(I, s4)), x, y), .5 + w1 + w2), j
        t, j = go(0, lo0 or FL, hi0 or FH); assert j == len(z), 'tokens left'; return t
    def zpar(s, z, i, lo, hi):
        AX = {'c': 0, 'x': 1, 'y': 2}; OU = {'b-': 0, 'b+': 1, 'c-': 2, 'c+': 3}
        if z[i] in AX:
            a, c = AX[z[i]], int(z[i + 1]); assert lo[a] < c < hi[a], 'z cut outside'; h1, l2 = list(hi), list(lo); h1[a] = c; l2[a] = c; l, j = s.zpar(z, i + 2, lo, h1); r, j = s.zpar(z, j, l2, hi); return ('c', a, c, l, r, l[-1] + r[-1]), j
        if z[i] in OU: s.cnt['out'] += 1; return ('o', OU[z[i]], int(z[i + 1]), WO), i + 2
        assert z[i] == 'F', z[i]; t, j, w = s.lfm(z, i + 1); return ('f', t, (list(lo), list(hi)), w), j
    def emit(s, t, co, lo, hi):
        n = len(s.defs); g = Side.emit(s, t, co, lo, hi)
        for k in range(n, len(s.defs)):
            x = s.defs[k]
            if x[0] == 'H': s.defs[k] = (x[0], x[1], x[2].replace('sok_tree arZ pt5 ', 'sok_treeM arZ pt5 Q2AF.ptM ').replace('nz_tree arZ pt5 ', 'nz_treeM arZ pt5 Q2AF.ptM '))
        return g
def main():
    mp, certs, cells, res, ncf, outd, pre = sys.argv[1:8]; opt = dict(x.split('=', 1) for x in sys.argv[8:]); ns = opt.get('NS', 'HCKZ'); SPLIT = float(opt.get('SPLIT', 420)); BIN = float(opt.get('BIN', 260)); LIM = float(opt.get('LIM', 20)); want = set(open(opt['ONLY']).read().split()) if 'ONLY' in opt else None; R = {}
    for fn in res.split(','):
        for ln in open(fn):
            w = ln.rstrip('\n').split('\t')
            if want is not None and w[0] not in want: continue
            if int(w[4]) > 0: R.setdefault((w[0], w[2]), w)
    names = sorted({a for a, b in R if (a, 'S') in R and (a, 'N') in R}); NC = collections.defaultdict(dict); NS_ = set(names)
    for fn in ncf.split(','):
        for ln in open(fn):
            f = ln.rstrip('\n').split('\t')
            if f[0] in NS_: NC[f[0]][(f[1], int(f[2]))] = tuple(f[3:5])          # certificate, side, k, json of the sharp record, json of the wide one
    KT, CE, D = {}, {}, {}
    for ln in open(mp):
        f = ln.rstrip('\n').split('\t'); c = f[7] + '.' + f[8]
        if c in NS_: KT[c] = (f[3], f[4], f[5], f[6])
    for ln in open(cells):
        w = ln.split()
        if w[0] in NS_: CE[w[0]] = '(WDL1.mkBoxW %s)' % ' '.join('(%d)' % int(x) for x in w[1:7]) if opt.get('ROW', '1') == '1' else KP.CELL[w[1]]
    for ln in open(certs):
        nm = ln.split(' ', 1)[0]
        if nm not in NS_ or nm in D: continue
        w = ln.split(); assert w[3] == '11'; lo, hi = [float(x) for x in w[12:15]], [float(x) for x in w[15:18]]; p = [int(x) for x in w[18:]]; assert len(p) == 792; D[nm] = (w[2], [int(x) for x in w[6:9]], [int(x) for x in w[9:12]], max(max(x + 1 for x in lo), max(1 - x for x in hi)), [(p[72 * a:72 * a + 35], p[72 * a + 35:72 * a + 70], p[72 * a + 70], p[72 * a + 71]) for a in range(11)])
    st = []; jobs = []; TOT = collections.Counter(); ng = 0
    for nm in names:
        cls, pc, h, dl, P = D[nm]; X, kr, km, kc = KT[nm]
        if dl > 1e-6: st.append((nm, 'part of the box only')); continue
        i = '0'; c = 'FLW494.' + nm.rsplit('.', 1)[0] + '.c' + nm.rsplit('.', 1)[1]; p = '.two' if cls == '1' else '.three'; C, Lz, B = (CE[nm], '([] : List KL2.DB)', '[]') if opt.get('ROW', '1') == '1' else ('WDL1.F.CB.c%s.C' % CE[nm], 'KL2.fold%s' % cls, 'A2FB1.PF.boxesC%s' % cls); mod = '%s.%s%04d' % (ns, pre, ng); ng += 1; o = []
        try:
            sd = {}
            for k in 'SN': q = Side(i, k, X, C, Lz, NC[nm], LIM); t = q.parse(R[(nm, k)][-1].split()); q.top = q.emit(t, (c + '_pc', c + '_h', 'p0', 'kl', None, (pc, h)), FL, FH); sd[k] = q
        except (AssertionError, RU.Unread, KeyError) as e: st.append((nm, 'UNREAD %s %s' % (type(e).__name__, str(e)[:150]))); TOT['unread'] += 1; continue
        cnt = sd['S'].cnt + sd['N'].cnt; TOT.update(cnt); sec = sd['S'].sec + sd['N'].sec
        doc = '/-! certificate %s: %s; estimate %.0f s -/' % (nm, ' '.join('%s %d' % x for x in sorted(cnt.items())), sec)
        base = ['theorem vb : N11.vbC %s.Fp = true := by decide +kernel' % X, 'noncomputable def p0 : List KL2.CP := [%s]' % ',\n  '.join('⟨[%s], [%s], %d, %d⟩' % (', '.join(map(I, a)), ', '.join(map(I, b)), r, q) for a, b, r, q in P), 'theorem kl : lenN 11 p0 = true := by decide +kernel']
        last = ['theorem a0 : polP %s %s %s %s_pc %s_h %s_rR %s_rI %s_X p0 = true := by decide +kernel' % (kr, km, kc, c, c, c, c, c)] + ['theorem kp0 (hEq : GBRest.EdgeClosed GBRest.EqCubesReg) (T : C143L1.LBox) : InKW %s (HDP1.certSet %s %s %s %s %s_pc %s_h %s_rR %s_rI %s_X T (FLW494.Reg0 %s %s)) :=\n  inKW_sok hEq %s %s %s %s %s_lok (by decide) rfl rfl a0 (C := %s) (L := %s) %s %s T' % (p, X, kr, km, kc, c, c, c, c, c, C, B, X, kr, km, kc, km, C, Lz, sd['S'].top, sd['N'].top)]
        imp = ['import HCLK.AffV1', 'import FLW494.' + nm.rsplit('.', 1)[0], 'import MixTMKitsV5'] + (['import WDL1.BoxW'] if opt.get('ROW', '1') == '1' else ['import WDL1.F.CB.c%s' % CE[nm]])
        def put(m, im, body, ax=None):
            hd = im + ['', 'set_option autoImplicit false', 'set_option linter.all false', 'set_option exponentiation.threshold 5000', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', 'set_option Elab.async false', '',
              '/-! # %s (hfarCL2, input 3, hD, open pairs; gen_kz_v2.py): the blocks of the pair certificate %s and their sign partners in `HDFIN.KW`. Standard axioms only. -/' % (m, nm), '', 'namespace %s' % mod, '', 'open C14HD (stI)\nopen U0AN U0AN.G F2NG HDP1 RTKC RTHD1 HDFIN MixTMKits5 FLW494 HCLK HA1.GK HA1.GK.TM2 RT0A.P384\nopen RCLOC.EdgeW (MPos)', '']
            f = os.path.join(outd, m.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(f), exist_ok=True); open(f, 'w').write('\n'.join(hd + body + ['', 'end %s' % mod, ''] + (['#print axioms %s' % x for x in ax] if ax else [])) + '\n')
        al = sd['S'].defs + sd['N'].defs
        if sec <= SPLIT: put(mod, imp, [doc] + base + [x[2] for x in al] + last, [mod + '.kp0']); jobs.append((mod, sec, nm, 1, '-'))
        else:
            put(mod + 'b', imp, [doc] + base + [x[2] for x in al if x[0] == 'D']); jobs.append((mod + 'b', 5, nm, 0, '-')); hv = sorted((x for x in al if x[0] == 'H'), key=lambda x: -x[1]); nb = max(1, math.ceil(sum(x[1] for x in hv) / BIN)); bins = [[0., []] for _ in range(nb)]
            for x in hv: y = min(bins, key=lambda y: y[0]); y[0] += x[1]; y[1].append(x[2])
            for n, (w, tx) in enumerate(bins): put('%sh%02d' % (mod, n), ['import %sb' % mod], tx); jobs.append(('%sh%02d' % (mod, n), w, nm, 1, mod + 'b'))
            hs = ['%sh%02d' % (mod, n) for n in range(nb)]; put(mod, ['import ' + h for h in hs], [x[2] for x in al if x[0] == 'J'] + last, [mod + '.kp0']); jobs.append((mod, 6, nm, 2, ','.join(hs)))
        st.append((nm, 'OK', mod + '.kp0', '%.0f' % sec))
    open(outd + '/%s.jobs' % pre, 'w').write(''.join('%s\t%.0f\t%s\t%d\t%s\n' % j for j in sorted(jobs, key=lambda x: (x[3], -x[1])))); open(outd + '/%s.status' % pre, 'w').write(''.join('\t'.join(x) + '\n' for x in st)); print('certificates', len(names), 'modules', len(jobs), 'seconds %.0f' % sum(j[1] for j in jobs), dict(TOT)); print('\n'.join('\t'.join(x) for x in st if x[1] != 'OK')[:1500])
