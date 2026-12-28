"""texts.py: the Lean texts of one cell of the package LCW out of its table (tables.py) and the numbers of its certificates (package GCPL). Everything is whole numbers; nothing is searched.
files(t, num) -> {module name: function that gives its text}.  t = table of the cell; num(module) = {prefix: (pc, h, B)}, the numbers of the certificates of one module of GCPL."""
import re, collections
from whole_numbers import D, O1, record, q_of, consts
import groups

OPT = 'set_option autoImplicit false\nset_option linter.unusedVariables false\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n\n'
BY = {'v7': 'coneBoth2', 'v8': 'coneBoth2', 'v9': 'coneBoth2', 'v19': 'cenCell1, after coneBoth2', 'v21': 'cenCell1, after coneBoth2', 'v22': 'cenCell1, after coneBoth2'}
MBK = 64; SUB = 400; PN = 500; KBIG = 1500; KP = 700; SG = 4; nd = 'noncomputable def'; zs = range(120)
bn = lambda b: '⟨%s⟩' % ', '.join(str(x + O1) for x in b)
fi = lambda a: '⟨%d, %d⟩' % (a[0] + O1, a[1])
cf = lambda a: '⟨%s, %s⟩' % (fi(a[0]), fi(a[1]))
ccT = lambda q: '⟨%s, %s, %s, %s, %s, %s, %s, %s, %s⟩' % (fi(q['r2']), fi(q['r3']), fi(q['r26']), fi(q['r36']), fi(q['t']), cf(q['a2']), cf(q['a22']), cf(q['e0']), cf(q['e1']))
enT = lambda q: '⟨%s, %d, %d⟩' % (', '.join(str(v) for v in q['u']), q['t0'], q['t1'])


class Tree:
    """the cut tree in preorder: end[i] = first place behind the part that begins at i"""
    def __init__(s, T):
        n = len(T); s.T = T; s.end = [0] * n; st = []
        for i in range(n - 1, -1, -1):
            if isinstance(T[i][0], int): a = s.end[i + 1]; s.end[i] = s.end[a]
            else: s.end[i] = i + 1
    def size(s, i): return s.end[i] - i
    def term(s, i):
        out = []; close = []; T = s.T
        for k in range(i, s.end[i]):
            x = T[k]
            if isinstance(x[0], int): out.append('.nd %d %d (' % (x[0], x[1] + O1)); close.append(s.end[k + 1]); continue
            out.append(('.lf %d' if x[0] == 'l' else '.o %d') % x[1]); e = k + 1
            while close:
                if close[-1] == e: out.append(') ('); close[-1] = -1; break
                if close[-1] == -1: out.append(')'); close.pop(); continue
                break
        return ''.join(out)


def files(t, num):
    Q0 = t['q']; gen = t['gen']; B_ = gen in ('v19', 'v21', 'v22'); cell = t['cell']; none = 65535 if B_ else 9999; bits = 16 if B_ else 14; C = t['C']; F = collections.OrderedDict()
    ct = '_'.join(str(int(v) + (75 if i < 2 else 0)) for i, v in enumerate(cell.split('_'))); hd = lambda x: '/-! written by gen_lcw_%s.py (%s, after stripEx1, rkLFH1 and lean2Desk1, 2026-12-24): cell %s of the light chart (count %s, branch 2), with windows of the count at place B: %s -/\n\n' % (gen, BY[gen], cell, ct, x)
    LL = t['recs']; H = t['parts']; WA = [w for h in H for w in h['W']]; mix = any(w[1] in 'lm' for w in WA); hh = any(w[1] == 'h' for w in WA); KR = ('RKPW.KRAH' if mix else 'RKPW.KRVH') if hh else ('KRA' if mix else 'KRV'); memo = {}
    def rec(r):
        k = r[0], r[1]
        if k not in memo: memo[k] = record(r[2], r[3], *num(r[0])[r[1]])
        return memo[k]
    def rtext(r): x = rec(r); return '⟨.%s, %d, %d, %s, [%s]⟩' % (r[2], 2 if r[2] == 'N' else 1, r[4], ', '.join(bn(v) for v in [x['b'], x['e'], x['f']] + x['Z'][2:7]), ', '.join(bn(v) for v in q_of(x, r[5])))
    nm = lambda r: '%s.%s' % (r[0], r[1])
    def ctext(r):
        m = nm(r)
        if r[2] != 'N': return '.s ⟨.%s, %s_pc, %s_h, %s_B, fun _ _ _ => True⟩' % (r[2], m, m, m)
        return '.p ⟨GCPP.ppIV%d, MixTMKitsW192.K9, MixTMKitsW192.K6, %s_pc, %s_h, %s_rR, %s_rI, %s_nw.1, %s_B, %d⟩' % ((r[3],) + (m,) * 6 + (rec(r)['dl'],))
    ttext = lambda r: 'tubeT_true %s_tube' % nm(r) if r[2] != 'N' else '%s_tubeN' % nm(r)
    # the records
    Q = Q0; app = lambda v: v[0] if len(v) == 1 else '%s ++ (%s)' % (v[0], app(v[1:]))
    if not B_:
        def d4(): return 'import LCJ.CellV3\n\n' + OPT + hd('the records of the 120 solutions') + 'namespace LCW.D4.%s\n\nopen LCJ\n\n' % Q0 + ''.join('%s x%d : List Pf := [%s]\n' % (nd, z, ',\n  '.join(rtext(x) for x in LL[z])) for z in zs) + '\n%s L : List (List Pf) := [%s]\n\nend LCW.D4.%s\n' % (nd, ', '.join('x%d' % z for z in zs), Q0)
        F['LCW.D4.%s' % Q0] = d4
    else:
        BL = {z: [LL[z][i:i + 32] for i in range(0, len(LL[z]), 32)] for z in zs}; DP = []; cur = []; cs = 0; at = collections.defaultdict(list)
        for z in zs:
            for k0 in range(0, max(1, len(BL[z])), 16):
                n_ = len(BL[z][k0:k0 + 16])
                if cur and cs + n_ > 128: DP.append(cur); cur = []; cs = 0
                cur.append((z, k0)); cs += n_
        DP.append(cur)
        for p, g in enumerate(DP):
            for z, k0 in g: at[z].append('LCW.D4.%s_%d.b%d_%d' % (Q0, p, z, k0))
            def d4p(p=p, g=g): return 'import LCJ.CellV3\n\n' + OPT + hd('the records of the 120 solutions, in blocks of 32, part %d of %d' % (p + 1, len(DP))) + 'namespace LCW.D4.%s_%d\n\nopen LCJ\n\n' % (Q0, p) + ''.join('%s b%d_%d : List (List Pf) := [%s]\n' % (nd, z, k0, ',\n  '.join('[' + ',\n  '.join(rtext(x) for x in q_) + ']' for q_ in BL[z][k0:k0 + 16])) for z, k0 in g) + '\nend LCW.D4.%s_%d\n' % (Q0, p)
            F['LCW.D4.%s_%d' % (Q0, p)] = d4p
        CH = [(z, k0) for z in zs for k0 in range(0, max(1, len(BL[z])), 16)]; CL = [[x for q_ in BL[z][k0:k0 + 16] for x in q_] for z, k0 in CH]; long_ = [z for z in zs if len(at[z]) > 1]
        def d4():
            o = [''.join('import LCW.D4.%s_%d\n' % (Q0, p) for p in range(len(DP))) + 'import LCW.FastV5\n\n' + OPT + hd('the records of the 120 solutions, from their %d parts' % len(DP)), 'namespace LCW.D4.%s\n\nopen LCJ\n\n' % Q0]
            for z in zs: o.append('%s b%d : List (List Pf) := %s\n%s x%d : List Pf := b%d.flatten\n' % (nd, z, app(at[z]), nd, z, z))
            for m_, (z, k0) in enumerate(CH): o.append('%s y%d : List Pf := %s\n' % (nd, m_, 'x%d' % z if len(at[z]) == 1 else 'List.flatten %s' % at[z][k0 // 16]))
            o.append(D4END(nd, zs, CH, long_, Q0)); return ''.join(o)
        F['LCW.D4.%s' % Q0] = d4
    # constants, leaves, cut trees, tests of the leaves, for the whole rectangle of the root or for each of its halves
    for hi, h in enumerate(H):
        Q = Q0 + h['lt']; whole(F, t, h, Q, Q0, t['trees'][hi], t['IX'][hi], rec, dict(B_=B_, none=none, bits=bits, mix=mix, hh=hh, KR=KR, hd=hd, C=C, gen=gen, cell=cell, LL=LL))
    if len(H) > 1:
        def b4(): return 'import LCJ.CellV3\n\n' + OPT + hd('the cell box and the whole rectangle of the root') + 'namespace LCW.B4.%s\n\nopen LCJ\n\n/-- masses and `s` of the cell -/\n%s C : BN := %s\n/-- rectangle of the root `a2` -/\n%s A : RN := %s\n\nend LCW.B4.%s\n' % (Q0, nd, bn(C), nd, bn(t['A']), Q0)
        def t4(): return 'import LCW.B4.%s\n\n' % Q0 + OPT + hd('the cell box and the whole rectangle of the root; the cut trees are those of the pieces') + 'namespace LCW.T4.%s\n\nopen LCJ\n\n@[reducible] %s C : BN := LCW.B4.%s.C\n@[reducible] %s A : RN := LCW.B4.%s.A\n\nend LCW.T4.%s\n' % (Q0, nd, Q0, nd, Q0, Q0)
        def p4():
            T = lambda x: 'LCW.T4.%s%s.A' % (Q0, x); one = lambda x: '(LCW.P4.%s%s.pts KW SG fun l hl x hx => good2_sub (by decide +kernel) (hg l hl x hx))' % (Q0, x); n = [h['lt'] for h in H]; lib = 'RKPW.MixHV1' if hh else 'LCW.MixV2'
            pr = 'cellPtsW_cut (A1 := %s) (A2 := %s) (by decide +kernel)\n    %s\n    %s' % (T(n[0]), T(n[1]), one(n[0]), one(n[1]))
            return 'import %s\nimport LCW.CutV1\nimport LCW.T4.%s\nimport LCW.D4.%s\n' % (lib, Q0, Q0) + ''.join('import LCW.P4.%s%s\n' % (Q0, x) for x in n) + '\n' + OPT + hd('the solutions at every place, from the pieces of the rectangle of the root') + 'namespace LCW.P4.%s\n\nopen LCJ LCW\n\n/-- **the cell from the pieces of the rectangle of its root**: at every place `a3 = - a2`, or 120 different own solutions, or a window with enough of them outside the region -/\ntheorem pts (KW : KP) (SG : SP) (hg : ∀ l ∈ LCW.D4.%s.L, ∀ x ∈ l, Good2 KW SG LCW.T4.%s.C LCW.T4.%s.A x) : CellPtsW KW SG %s LCW.T4.%s.C LCW.T4.%s.A :=\n  %s\n\nend LCW.P4.%s\n\n#print axioms LCW.P4.%s.pts\n' % (Q0, Q0, Q0, Q0, KR, Q0, Q0, pr, Q0, Q0)
        F['LCW.B4.%s' % Q0] = b4; F['LCW.T4.%s' % Q0] = t4; F['LCW.P4.%s' % Q0] = p4
    # the certificates
    lk, v3 = ('LCJ.LinkN1', '3') if t['online'] else ('LCJ.LinkV5', '2'); grp = []; Q = Q0
    if B_: ms = range(len(CL)); LZ_ = CL
    else: ms = zs; LZ_ = LL
    mods = lambda ls: ''.join('import %s\n' % m for m in collections.OrderedDict.fromkeys(x[0] for l in ls for x in l))
    if B_: cdef = lambda z: '/-- certificates of the solution %d%s -/\n%s c%d : List CS := [%s]\n' % (CH[z][0], '' if len(at[CH[z][0]]) == 1 else ', from the record %d on' % (32 * CH[z][1]), nd, z, ', '.join(ctext(x) for x in LZ_[z]))
    else: cdef = lambda z: '/-- the certificates of the solution %d -/\n%s c%d : List CS := [%s]\n' % (z, nd, z, ', '.join(ctext(x) for x in LZ_[z]))
    tdef = lambda z: 'theorem t%d : ∀ c ∈ c%d, c.Tube :=\n  %s\n' % (z, z, ''.join('List.forall_mem_cons.mpr ⟨%s, ' % ttext(x) for x in LZ_[z]) + 'List.forall_mem_nil _' + '⟩' * len(LZ_[z]))
    if sum(map(len, LL)) > KBIG:
        cur = []; cs = 0
        for z in ms:
            if cur and cs + len(LZ_[z]) > KP: grp.append(cur); cur = []; cs = 0
            cur.append(z); cs += len(LZ_[z])
        grp.append(cur); im = ''.join('import LCW.K5.%s_%d\n' % (Q, i) for i in range(len(grp))); wk = {z: 'LCW.K5.%s_%d.' % (Q, i) for i, g in enumerate(grp) for z in g}
        for i, g in enumerate(grp):
            def k5(i=i, g=g):
                say = 'certificates (package GCPL) of the solutions %d to %d fit their records' % (CH[g[0]][0], CH[g[-1]][0]) if B_ else 'the certificates (package GCPL) of the solutions %d to %d fit their records' % (g[0], g[-1])
                return 'import %s\nimport MixTMKitsW192V1\nimport LCW.D4.%s\n' % (lk, Q0) + mods([LZ_[z] for z in g]) + '\n' + OPT + hd(say) + 'namespace LCW.K5.%s_%d\n\nopen LCJ\n\nnoncomputable section\n\n' % (Q0, i) + ''.join(cdef(z) + tdef(z) + 'theorem k%d : okTwo%s LCW.D4.%s.%s%d c%d = true := by decide +kernel\n\n' % (z, v3, Q0, 'y' if B_ else 'x', z, z) for z in g) + 'end\n\nend LCW.K5.%s_%d\n' % (Q0, i)
            F['LCW.K5.%s_%d' % (Q, i)] = k5
    else: im = None; wk = {z: '' for z in ms}
    def k4():
        o = [(im if grp else 'import %s\nimport MixTMKitsW192V1\nimport LCW.D4.%s\n' % (lk, Q0) + mods(LZ_)) + 'import LCW.B4.%s\n\n' % Q0 + OPT + hd('the records are good, from the certificates (package GCPL) and their kills'), 'namespace LCW.K4.%s\n\nopen LCJ\n\nnoncomputable section\n\n' % Q0]; L_ = 'LC' if B_ else 'L'
        if not grp: o += [cdef(z) for z in ms]
        o.append('\n/-- the certificates of the cell, solution by solution -/\n%s certs : List (List CS) := [%s]\n\n' % (nd, ', '.join('%sc%d' % (wk[z], z) for z in ms)))
        if not grp: o += [tdef(z) for z in ms]
        o.append('\ntheorem tubes : ∀ l ∈ certs, ∀ c ∈ l, c.Tube :=\n  %sList.forall_mem_nil _%s\n\n' % (''.join('List.forall_mem_cons.mpr ⟨%st%d, ' % (wk[z], z) for z in ms), '⟩' * len(ms)))
        o.append('theorem ok : okAll%s LCW.D4.%s.%s certs = true := by decide +kernel\n\n' % (v3, Q0, L_) if not grp else 'theorem okc {l : List Pf} {c : List CS} {L : List (List Pf)} {M : List (List CS)} (h1 : okTwo%s l c = true) (h2 : okAll%s L M = true) : okAll%s (l :: L) (c :: M) = true := by\n  simp only [okAll%s, h1, h2, Bool.and_self]\n\ntheorem ok : okAll%s LCW.D4.%s.%s certs = true :=\n  %srfl%s\n\n' % (v3, v3, v3, v3, v3, Q0, L_, ''.join('okc %sk%d (' % (wk[z], z) for z in ms), ')' * len(ms)))
        if B_: o.append('/-- **the records of the cell are good if the certificates are killed** -/\ntheorem good (KW : KP) (hk : ∀ l ∈ certs, ∀ c ∈ l, c.Kill KW LCW.B4.%s.C LCW.B4.%s.A) : ∀ l ∈ LCW.D4.%s.L, ∀ x ∈ l, Good2 KW SGp LCW.B4.%s.C LCW.B4.%s.A x := by\n  intro l hl x hx\n  obtain ⟨y, hy, hxy⟩ := List.mem_flatten.mp (LCW.D4.%s.hLC ▸ List.mem_flatten.mpr ⟨l, hl, hx⟩ : x ∈ LCW.D4.%s.LC.flatten)\n  exact good%s_of_all ok tubes hk y hy x hxy\n\nend\n\nend LCW.K4.%s\n\n#print axioms LCW.K4.%s.good\n' % (Q, Q, Q, Q, Q, Q, Q, v3, Q, Q))
        else: o.append('/-- **the records of the cell are good if the certificates are killed** -/\ntheorem good (KW : KP) (hk : ∀ l ∈ certs, ∀ c ∈ l, c.Kill KW LCW.B4.%s.C LCW.B4.%s.A) : ∀ l ∈ LCW.D4.%s.L, ∀ x ∈ l, Good2 KW SGp LCW.B4.%s.C LCW.B4.%s.A x := good%s_of_all ok tubes hk\n\nend\n\nend LCW.K4.%s\n\n#print axioms LCW.K4.%s.good\n' % (Q, Q, Q, Q, Q, v3, Q, Q))
        return ''.join(o)
    F['LCW.K4.%s' % Q0] = k4
    return F


def D4END(nd, zs, CH, long_, Q):
    ys = ', '.join('y%d' % m_ for m_ in range(len(CH)))
    return '\n%s L : List (List Pf) := [%s]\n%s BB : List (List (List Pf)) := [%s]\ntheorem hL : BB.map List.flatten = L := rfl\ntheorem hB : (BB.all fun b => LCW.okBlW 32 b) = true := by decide +kernel\n%s LC : List (List Pf) := [%s]\ntheorem hLC : L.flatten = LC.flatten := by\n  simp only [L, LC, %s, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc%s]\n\nend LCW.D4.%s\n' % (nd, ', '.join('x%d' % z for z in zs), nd, ', '.join('b%d' % z for z in zs), nd, ys, ys, ''.join(', x%d, b%d' % (z, z) for z in long_) + (', List.flatten_append' if long_ else ''), Q)


def whole(F, t, h, Q, Q0, T, IX, rec, k):
    """constants, leaves, cut tree, tests of the leaves and the theorem of one rectangle of the root"""
    B_, none, bits, mix, hh, KR, hd, C, gen, cell, LL = [k[x] for x in ('B_', 'none', 'bits', 'mix', 'hh', 'KR', 'hd', 'C', 'gen', 'cell', 'LL')]; A, RR, n0, n1, WL = h['A'], h['R'], t['n0'], t['n1'], h['W']; B = 'LCW.B4.%s' % Q; NL = len(IX); tr = Tree(T); drop = set(h['D'])
    w = (lambda s: s) if Q == Q0 else (lambda s: s.replace('LCW.D4.%s.' % Q, 'LCW.D4.%s.' % Q0).replace('import LCW.D4.%s\n' % Q, 'import LCW.D4.%s\n' % Q0)); WTY = 'List (ℕ × RKPW.WK5)' if hh else 'List (ℕ × WK)'; NB = (NL + MBK - 1) // MBK
    # numbers of the upper nodes and the parts below them
    tops = []; prt = []; bx = ['%s b0 : BN := bst R n0 n1\n' % nd]
    def walk(i):
        n = len(tops); tops.append(None)
        if tr.size(i) <= PN: tops[n] = ('p',); prt.append((n, i)); return n
        ax, m = T[i]; l = len(tops); bx.append('%s b%d : BN := BN.cutL b%d %d %d\n' % (nd, l, n, ax, m + O1)); walk(i + 1); r = len(tops); bx.append('%s b%d : BN := BN.cutR b%d %d %d\n' % (nd, r, n, ax, m + O1)); walk(tr.end[i + 1]); tops[n] = ('n', ax, m + O1, l, r); return n
    walk(0); mod = []; cur = []; cs = 0
    for n, i in prt:
        if cur and cs + tr.size(i) > t['pm']: mod.append(cur); cur = []; cs = 0
        cur.append((n, i)); cs += tr.size(i)
    if cur: mod.append(cur)
    four = (['theorem scc : okCC sc (cut400 C) (cfR A) se = true := %s\n'] if mix else []) + ['theorem st : EZGCP.startB (zbOf C) (cvR A) (R : ℤ) = true := %s\n', 'theorem nu : EZGCP.nuB (zbOf C) (n0 : ℤ) (n1 : ℤ) = true := %s\n', 'theorem cc : okCC c C (cfR A) e = true := %s\n', 'theorem hR : (Nat.ble R O1 && Nat.blt O1 A.c) = true := %s\n']; fn = (['scc'] if mix else []) + ['st', 'nu', 'cc', 'hR']
    box = []
    def boxes():
        if not box:
            st = [(0, [-RR, RR, 0, RR, n0, n1])]
            while st:
                i, b = st.pop(); x = T[i]
                if x[0] == 'l': box.append(b)
                elif x[0] != 'o': l, r = list(b), list(b); l[2 * x[0] + 1] = x[1]; r[2 * x[0]] = x[1]; st.append((tr.end[i + 1], r)); st.append((i + 1, l))
        return box
    def leaves(a, e):
        b = boxes(); return ['(%s, .%s, %d)' % (bn(b[j]), 'D' if j in drop else 'Z', sum((none if v == 65535 else v) << (bits * n) for n, v in enumerate(IX[j]))) for j in range(a, min(e, NL))]
    block = lambda k_: '%s H%d : List (BN × Lo × ℕ) := [%s]\n' % (nd, k_, ',\n  '.join(leaves(MBK * k_, MBK * k_ + MBK)))
    if B_:
        for p in range((NB + 127) // 128):
            def b4p(p=p): return 'import LCJ.CellV3\n\n' + OPT + hd('the leaves of the cut tree, blocks %d to %d' % (128 * p, min(NB, 128 * p + 128) - 1)) + 'namespace LCW.B4.%s_%d\n\nopen LCJ\n\n' % (Q, p) + ''.join(block(k_) for k_ in range(128 * p, min(NB, 128 * p + 128))) + '\nend LCW.B4.%s_%d\n' % (Q, p)
            F['LCW.B4.%s_%d' % (Q, p)] = b4p
    def b4():
        imp = ('import RKPW.MixHV1' if hh else 'import LCW.MixV2') + '\nimport LCW.DecV1\nimport LCW.BlkW1\n' + ('import LCW.FastV5\n\n' if B_ else '\n'); c = consts(C, A)
        cst = '/-- masses and `s` of the cell -/\n%s C : BN := %s\n/-- rectangle of the root `a2` -/\n%s A : RN := %s\n%s c : CC := %s\n%s e : Ends := %s\n%s R : ℕ := %d\n%s n0 : ℕ := %d\n%s n1 : ℕ := %d\n\n' % (nd, bn(C), nd, bn(A), nd, ccT(c), nd, enT(c), nd, RR, nd, n0, nd, n1)
        if mix: sc = consts(list(C[:5]) + [-(-399 * D // 400)], A); cst += '/-- the part `s ≤ 399/400` of the cell -/\n%s sc : CC := %s\n%s se : Ends := %s\n\n' % (nd, ccT(sc), nd, enT(sc))
        cst += '/-- the leaves: box, kind of the records that may drop out, record numbers of the 120 solutions (%d bits each), in blocks of %d -/\n' % (bits, MBK)
        if not B_: cst += ''.join(block(k_) for k_ in range(NB))
        cst += '%s Bs : List (List (BN × Lo × List ℕ)) := [%s]\n%s G : List (BN × Lo × List ℕ) := Bs.flatten\ntheorem gq (j : ℕ) : G.getD j g0 = gbW %d Bs g0 j := flatW_getD (by norm_num) _ Bs (by decide +kernel) j\n\n' % (nd, ', '.join('G16 LCW.B4.%s_%d.H%d' % (Q, k_ // 128, k_) if B_ else 'G4 H%d' % k_ for k_ in range(NB)), nd, MBK)
        cst += '/-- the window leaves: number of the leaf, kind of window and its numbers (`b`, `t`: row, `Re w^2` from, to, size, radii; `l`, `m`: `h` from, to) -/\n%s W : %s := [%s]\n\n' % (nd, WTY, ',\n  '.join(('(%d, .inr ⟨%s⟩)' % (j, ', '.join(map(str, x))) if kd == 'h' else ('(%d, .inl (.%s ⟨%s⟩))' if hh else '(%d, .%s ⟨%s⟩)') % (j, kd, ', '.join(map(str, x)))) for j, kd, x in WL))
        return (''.join('import LCW.B4.%s_%d\n' % (Q, p) for p in range((NB + 127) // 128)) if B_ else '') + imp + OPT + hd('constants, leaves, numbers of the window leaves, boxes of the parts of the cut tree') + 'namespace %s\n\nopen LCJ LCW\n\n' % B + cst + '/-- the boxes of the upper nodes of the tree -/\n' + ''.join(bx) + '\n' + ''.join(x % 'by decide +kernel' for x in four) + '\nend %s\n' % B
    F[B] = b4; pcB = '(fun j => (%s.G.getD j g0).1)' % B; wo = {n: 'LCW.V4.%s_%d' % (Q, i) for i, M in enumerate(mod) for n, _ in M}
    def term(i):
        x = T[i]
        return '.lf %d' % x[1] if x[0] == 'l' else '.o %d' % x[1] if x[0] == 'o' else '.nd %d %d (%s) (%s)' % (x[0], x[1] + O1, term(i + 1), term(tr.end[i + 1]))
    def txt(i, defs, top=False):
        x = T[i]
        if x[0] in ('l', 'o'): return term(i)
        if tr.size(i) <= SUB and not top: defs.append(term(i)); return 'T%d' % (len(defs) - 1)
        l = txt(i + 1, defs); r = txt(tr.end[i + 1], defs); return '.nd %d %d (%s) (%s)' % (x[0], x[1] + O1, l, r)
    for i, M in enumerate(mod):
        def v4(i=i, M=M):
            v = 'LCW.V4.%s_%d' % (Q, i); q = ['import %s\n\n' % B + OPT + hd('the cut tree, part %d of %d' % (i + 1, len(mod))), 'namespace %s\n\nopen LCJ LCW\n\n' % v]
            for n, a in M:
                defs = []; tp = txt(a, defs, True)
                for k_, d in enumerate(defs): q.append('%s T%d_%d : FT := %s\n' % (nd, n, k_, d))
                for k_ in range(len(defs) - 1, -1, -1): tp = tp.replace('T%d)' % k_, 'T%d_%d)' % (n, k_))
                q.append('%s T%d : FT := %s\n' % (nd, n, tp)); q.append('theorem cv%d : covF %s.c %s T%d %s.b%d = true := covW_eq (pc\' := fun j => (gbW %d %s.Bs g0 j).1) (fun j => congrArg Prod.fst (%s.gq j)) (by decide +kernel)\ntheorem ids%d : (T%d.ids.all fun j => Nat.blt j %d) = true := by decide +kernel\n\n' % (n, B, pcB, n, B, n, MBK, B, B, n, n, NL))
            return ''.join(q) + 'end %s\n' % v
        F['LCW.V4.%s_%d' % (Q, i)] = v4
    ref = lambda n, k_: '%s.%s%d' % (wo[n], {'T': 'T', 'c': 'cv', 'i': 'ids'}[k_], n) if n in wo else {'T': 'N%d', 'c': 'c%d', 'i': 'i%d'}[k_] % n
    def t4():
        q = ['import %s\n' % B + ''.join('import LCW.V4.%s_%d\n' % (Q, i) for i in range(len(mod))) + '\n' + OPT + hd('the cut tree in (Re p, Im p, rho2 / rho3) and its leaves, from its %d parts' % len(mod)), 'namespace LCW.T4.%s\n\nopen LCJ LCW\n\n' % Q]
        for x, ty in (('C', 'BN'), ('A', 'RN'), ('c', 'CC'), ('e', 'Ends'), ('R', 'ℕ'), ('n0', 'ℕ'), ('n1', 'ℕ'), ('G', 'List (BN × Lo × List ℕ)'), ('W', WTY)) + ((('sc', 'CC'), ('se', 'Ends')) if mix else ()): q.append('@[reducible] %s %s : %s := %s.%s\n' % (nd, x, ty, B, x))
        q.append('\n' + ''.join(x % (B + '.' + y) for x, y in zip(four, fn)) + '\ntheorem idn {n ax m : ℕ} {l r : FT} (h1 : (l.ids.all fun j => Nat.blt j n) = true) (h2 : (r.ids.all fun j => Nat.blt j n) = true) : ((FT.nd ax m l r).ids.all fun j => Nat.blt j n) = true := by\n  simp only [FT.ids, List.all_append, h1, h2, Bool.and_self]\n\n')
        for n in range(len(tops) - 1, -1, -1):
            if tops[n][0] == 'p': continue
            _, ax, m, l, r = tops[n]; q.append('%s N%d : FT := .nd %d %d %s %s\ntheorem c%d : covF %s.c %s N%d %s.b%d = true := covF_nd %s %s\ntheorem i%d : (N%d.ids.all fun j => Nat.blt j %d) = true := idn %s %s\n' % (nd, n, ax, m, ref(l, 'T'), ref(r, 'T'), n, B, pcB, n, B, n, ref(l, 'c'), ref(r, 'c'), n, n, NL, ref(l, 'i'), ref(r, 'i')))
        q.append('\n%s T : FT := %s\ntheorem cv : covF c (fun j => (G.getD j g0).1) T (bst R n0 n1) = true := %s\ntheorem ids : (T.ids.all fun j => Nat.blt j %d) = true := %s\n\nend LCW.T4.%s\n' % (nd, ref(0, 'T'), ref(0, 'c'), NL, ref(0, 'i'), Q)); return ''.join(q)
    F['LCW.T4.%s' % Q] = t4
    # the tests of the leaves
    PER = t['per']; parts = [(i, min(i + PER, NL)) for i in range(0, NL, PER)]; bt = (lambda j: ('RKPW.leafAH' if hh else 'LCW.leafA') + ' LCW.T4.%s.sc LCW.T4.%s.C LCW.T4.%s.A LCW.T4.%s.G LCW.T4.%s.W LCW.D4.%s.L %s' % (Q, Q, Q, Q, Q, Q, j)) if mix else (lambda j: 'RKPW.leafVH LCW.T4.%s.C LCW.T4.%s.A LCW.T4.%s.G LCW.T4.%s.W LCW.D4.%s.L %s' % (Q, Q, Q, Q, Q, j)) if hh else (lambda j: 'LCW.leafV LCW.T4.%s.C LCW.T4.%s.G LCW.T4.%s.W LCW.D4.%s.L %s' % (Q, Q, Q, Q, j))
    bs4 = lambda j: bt(j).replace('LCW.T4.', 'LCW.B4.')
    iv = '(ivF %s.C.l1 %s.C.h1)' % (B, B); tw = '(LCW.twA %s %s.sc %s.C %s.A)' % (iv, B, B, B) if mix else '(LCW.twV %s %s.C)' % (iv, B); tw = '(RKPW.bun2 %s (RKPW.bunH %s %s.C %s.A))' % (tw, iv, B, B) if hh else tw
    bgb = lambda j: 'LCW.leafGb %s %d %s.Bs %s.W LCW.D4.%s.L %s' % (tw, MBK, B, B, Q, j); top = lambda n: 'import LCW.D4.%s\nimport LCW.B4.%s\n\n' % (Q, Q)
    old = set(t.get('old_tests', []))      # in some cells the tests of the leaves were written by the next edition (gen_tests), a few of them (old_tests) by the edition of the cell
    for n, (a, e) in enumerate(parts):
        def s4(n=n, a=a, e=e):
            m = e - a; gs_ = gen if n in old else t.get('gen_tests', gen); hs = lambda x: hd(x).replace('gen_lcw_%s.py' % gen, 'gen_lcw_%s.py' % gs_)
            if B_:
                US = [[(i, [v + O1 for v in rec(LL[z][i])['e']], [v + O1 for v in rec(LL[z][i])['f']]) for i in sorted({IX[j][z] for j in range(a, e)} - {65535})] for z in zs]; PPt, TRt = groups.part(US, [IX[j] for j in range(a, e)])
                return top(n) + OPT + hs('the leaves %d to %d pass, tested together (LCW.FastV5): the records they use, a tree of thresholds' % (a, e - 1)) + 'namespace LCW.S4.%s_%d\n\nopen LCJ LCW\n\n%s PP : List (List UA) := %s\n%s TR : ST := %s\n\ntheorem q : partB %s %d %s.Bs %s.W LCW.D4.%s.BB PP TR %d %d = true := by decide +kernel\n\ntheorem bun : ∀ j, %d ≤ j → j < %d → %s = true := fun j h1 h2 => leafG_gb (%s.gq j) (partB_sound LCW.D4.%s.hL LCW.D4.%s.hB q j h1 h2)\n\nend LCW.S4.%s_%d\n' % (Q, n, nd, PPt, nd, TRt, tw, MBK, B, B, Q, a, m, a, e, bs4('j'), B, Q, Q, Q, n)
            hh_ = top(n) + OPT + hs('the leaves %d to %d pass' % (a, e - 1)) + 'namespace LCW.S4.%s_%d\n\nopen LCJ LCW\n\n' % (Q, n)
            if gs_ == 'v7': return hh_ + 'theorem bun : ∀ j, %d ≤ j → j < %d → %s = true := by\n  intro j h1 h2\n  have h : ((List.range %d).all fun i => %s) = true := by decide +kernel\n  have k := List.all_eq_true.mp h (j - %d) (List.mem_range.mpr (by omega))\n  have e : %d + (j - %d) = j := by omega\n  rw [e] at k\n  exact leafG_gb (%s.gq j) k\n\nend LCW.S4.%s_%d\n' % (a, e, bs4('j'), m, bgb('(%d + i)' % a), a, a, a, B, Q, n)
            gs = [(i, min(SG, e - i)) for i in range(a, e, SG)]; q = [hh_]
            for k_, (j0, m_) in enumerate(gs): q.append('theorem q%d : ((List.range %d).all fun i => %s) = true := by decide +kernel\n' % (k_, m_, bgb('(%d + i)' % j0)))
            q.append('\ntheorem key {j a n : ℕ} (h : ((List.range n).all fun i => %s) = true) (k1 : a ≤ j) (k2 : j < a + n) : %s = true := by\n  have k := List.all_eq_true.mp h (j - a) (List.mem_range.mpr (by omega))\n  have e : a + (j - a) = j := by omega\n  rw [e] at k\n  exact leafG_gb (%s.gq j) k\n\n' % (bgb('(a + i)'), bs4('j'), B))
            q.append('theorem bun : ∀ j, %d ≤ j → j < %d → %s = true := by\n  intro j h1 h2\n' % (a, e, bs4('j')))
            for k_, (j0, m_) in enumerate(gs[:-1]): q.append('  rcases Nat.lt_or_ge j %d with k%d | k%d\n  · exact key q%d (by omega) (by omega)\n' % (j0 + m_, k_, k_, k_))
            q.append('  exact key q%d (by omega) (by omega)\n\nend LCW.S4.%s_%d\n' % (len(gs) - 1, Q, n)); return ''.join(q)
        F['LCW.S4.%s_%d' % (Q, n)] = lambda s4=s4: w(s4())
    def p4():
        o = ['import LCW.T4.%s\nimport LCW.D4.%s\n' % (Q, Q) + ''.join('import LCW.S4.%s_%d\n' % (Q, n) for n in range(len(parts))) + '\n' + OPT + hd('the solutions at every place, from good records'), 'namespace LCW.P4.%s\n\nopen LCJ LCW\n\n' % Q]
        o.append('theorem bun : ∀ j ∈ LCW.T4.%s.T.ids, %s = true := by\n  intro j hj\n  have h : j < %d := Nat.blt_eq.mp (List.all_eq_true.mp LCW.T4.%s.ids j hj)\n' % (Q, bt('j'), NL, Q))
        for n, (a, e) in enumerate(parts[:-1]): o.append('  rcases Nat.lt_or_ge j %d with k%d | k%d\n  · exact LCW.S4.%s_%d.bun j %s k%d\n' % (e, n, n, Q, n, '(Nat.zero_le _)' if n == 0 else 'k%d' % (n - 1), n))
        n = len(parts) - 1; o.append('  exact LCW.S4.%s_%d.bun j %s h\n\n' % (Q, n, '(Nat.zero_le _)' if n == 0 else 'k%d' % (n - 1)))
        o.append('/-- **the cell %s**: at every place `a3 = - a2`, or 120 different own solutions (116 on a curve where four are missing), or the window with 108, 112 or 116 of them outside the region -/\ntheorem pts (KW : KP) (SG : SP) (hg : ∀ l ∈ LCW.D4.%s.L, ∀ x ∈ l, Good2 KW SG LCW.T4.%s.C LCW.T4.%s.A x) : CellPtsW KW SG KRV LCW.T4.%s.C LCW.T4.%s.A := by\n  intro ρ2 ρ3 s a2 s0 s1 p2 p3 h23 hC ha hQ\n  exact cellW LCW.T4.%s.st LCW.T4.%s.nu LCW.T4.%s.cc LCW.T4.%s.hR LCW.T4.%s.cv (fun j hj => leafV_sound (bun j hj)) hg s0 s1 p2 p3 h23 hC ha hQ\n\nend LCW.P4.%s\n\n#print axioms LCW.P4.%s.pts\n' % ((cell,) + (Q,) * 12))
        return ''.join(o).replace('SG KRV ', 'SG %s ' % KR).replace('leafV_sound (bun', ('RKPW.leafAH_sound LCW.T4.%s.scc (bun' % Q if mix else 'RKPW.leafVH_sound (bun') if hh else ('leafA_sound LCW.T4.%s.scc (bun' % Q if mix else 'leafV_sound (bun'))
    F['LCW.P4.%s' % Q] = lambda: w(p4())
