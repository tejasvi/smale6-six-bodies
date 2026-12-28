"""The texts of a side that hold no arithmetic of their own: names, boxes, the surface file (Phi) and the closing file (Side).

A side of a pair box is cut into pieces by halving along one of three axes: 0 = z, 1 = C, 2 = t.  A node of the cut tree is named by its region and the string of cuts,
two characters a cut: the axis, then 0 for the lower and 1 for the upper half.  The tree of a file is stored as one word in reading order: a digit 0, 1, 2 is a cut along
that axis (first the lower half, then the upper one), any other letter is a piece."""
from fractions import Fraction as Fr

HEAD = '\nset_option autoImplicit false\nset_option linter.all false\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n'
STORED = ('mineFar2, CVWRITE.py; input 3, hEdgeF1', 'mineFar2 CVWRITE.py, pmQ4strip1 cvw1.py; input 3, hEdgeF1')          # the words in the first comment of every file; Lean stores that comment, so they belong to the compiled file: [1] in the parts of 16 sides of class 0, [0] everywhere else
KEY = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2), (3, 0), (2, 1), (1, 2), (0, 3), (4, 0), (3, 1), (2, 2), (1, 3), (0, 4)]


def nm(p): return p.replace(':', '_')
def reg(p): return p.split(':')[0]
def rg(p): return 'phi%s lo%s hi%s' % ((reg(p),) * 3)
def tf(b): return 'true' if b else 'false'
def q_(x): x = Fr(x); return '%d' % x if x.denominator == 1 and x >= 0 else '((%d : ℚ) / %d)' % (x.numerator, x.denominator)
def pcl(P): return '⟨%s⟩' % ', '.join(q_(x) for x in P)
def qn(x): x = Fr(x); return '%d' % x if x.denominator == 1 and x >= 0 else '(%d)' % x if x.denominator == 1 else '(%d) / %d' % (x.numerator, x.denominator)


def leaves(root, word, k=1):
    """pieces of a stored tree: [(name, letters)], k letters a piece, and the cuts {name: axis}"""
    out, cuts, i = [], {}, 0; st = [root]
    while st:
        p = st.pop(); c = word[i]; i += 1
        if c in '012': cuts[p] = int(c); st.append(p + c + '1'); st.append(p + c + '0')
        else: out.append((p, word[i - 1:i - 1 + k])); i += k - 1
    assert i == len(word), 'the word of the tree does not end where the tree ends'
    return out, cuts


def box(roots, p):
    """box of a node: centre and half width along z, C, t"""
    r, w = p.split(':'); P = list(roots[int(r)])
    for i in range(0, len(w), 2): a = int(w[i]); h = P[3 + a] / 2; P[a] += h if w[i + 1] == '1' else -h; P[3 + a] = h
    return tuple(P)


def node(S, p, axis, names, rest=None):
    """the text of one inner node: two halves joined; rest = the bottom slab of its region that is closed elsewhere (or None)"""
    Tn, sd, cls = 'KGNS.T.' + S['tube'], tf(S['side'] == 'B'), 'mix%d' % S['cls']; a, b = p + '%d0' % axis, p + '%d1' % axis; under = lambda c: rest is not None and rest != c and rest.startswith(c); hb = lambda c: 'hb' + reg(c)
    hyp = '' if not under(p) else ' (%s : RLF1.LeafCloseDXrG 0 (MF2N.zsC %s.T %s G %s PB%s) (DBSWP.k0 .%s))' % (hb(p), Tn, sd, rg(p), reg(p), cls)
    arg = lambda c: hb(c) if c == rest else '(%s G hG%s)' % (names[c][1], ' ' + hb(c) if under(c) else '')
    return 'def P%s : XGQ.P.Pc := %s\ntheorem n%s (G : ℝ → ℝ → ℝ → Prop) (hG : ∀ p0 p1 p2, G p0 p1 p2 → 0 < p2)%s : RLF1.LeafCloseDXrG 0 (MF2N.zsC %s.T %s G %s P%s) (DBSWP.k0 .%s) :=\n  MF2N.leaf_nodeC (cls := .%s) %s.T %s G _ _ _ (ax := %d) (P0 := %s) (P1 := %s) (by decide +kernel) %s %s\n' % (
        nm(p), pcl(box(S['roots'], p)), nm(p), hyp, Tn, sd, rg(p), nm(p), cls, cls, Tn, sd, axis, names[a][0], names[b][0], arg(a), arg(b))


def phi_text(S):
    mod = 'MF2NS.' + S['name']
    return 'import MF2N.CoordV1\nimport KGNS.T.%s\n%s\n/-! # %s.Phi (%s, hard near sides): the surface of the pair box %s, one polynomial of degree 4 in (C, t) per z-region -/\n\nnamespace %s\n\n%s\nend %s\n' % (S['tube'], HEAD, mod, STORED[0], S['tube'], mod, '\n'.join(
        'def phi%d : MF2N.PH := ⟨%s⟩\ndef lo%d : ℚ := %s\ndef hi%d : ℚ := %s' % (i, ', '.join(q_(f.get(k, Fr(0))) for k in KEY), i, q_(lo), i, q_(hi)) for i, (lo, hi, f) in enumerate(S['regs'])), mod)


def side_text(S, parts):
    """parts = [(file name M<n>, root of its subtree, word)] in order: the nodes above the parts, the two ends of every region, the statement for the whole side"""
    mod, Tn, sd, cls = 'MF2NS.' + S['name'], 'KGNS.T.' + S['tube'], tf(S['side'] == 'B'), 'mix%d' % S['cls']; root = {r: (m, w) for m, r, w in parts}; names, cuts = {}, {}
    for r in root:
        for i in range(len(r), r.index(':') + 1, -2): cuts[r[:i - 2]] = int(r[i - 2])
    order, rest = [], {}
    def walk(p):
        if p in root: return
        if p not in cuts: rest[reg(p)] = p; return
        order.append(p); walk(p + '%d0' % cuts[p]); walk(p + '%d1' % cuts[p])
    for i in range(len(S['regs'])): walk('%d:' % i)
    for r, (m, w) in root.items(): pre = '%s.%s.' % (mod, m); names[r] = (pre + 'P' + nm(r), pre + ('n' if w[0] in '012' and not w.endswith('+') else 'l') + nm(r))
    T = ['/-- the bottom slab of region %s, from t = 0 on: closed elsewhere -/\ndef PB%s : XGQ.P.Pc := %s\n' % (k, k, pcl(box(S['roots'], q))) for k, q in rest.items()]
    for k, q in rest.items(): names[q] = ('PB' + k, 'hb' + k)
    for p in sorted(order, key=lambda x: -len(x)): T.append(node(S, p, cuts[p], names, rest.get(reg(p)))); names[p] = ('P' + nm(p), 'n' + nm(p))
    ends = [(x, v) for i, (a, b, _) in enumerate(S['regs']) for x, v in (('lo%d' % i, a), ('hi%d' % i, b))]; br = (lambda x: qn(x)) if S.get('ends') != 'plain' else (lambda x: qn(x)[1:-1] if Fr(x).denominator == 1 and x < 0 else qn(x))
    eq = '\n'.join('theorem %s_eq : %s = (%s : ℚ) := by decide +kernel' % (x, x, br(v)) for x, v in ends) + '\n'; xb = lambda i: ' hb%d' % i if str(i) in rest and rest[str(i)] != '%d:' % i else ''
    if S.get('join') == 'chain':
        z = [qn(a) for a, _, _ in S['regs']] + [qn(S['regs'][-1][1])]; n_ = len(S['regs']); L = ['have h%d := %s G hG\n  rw [lo%d_eq, hi%d_eq] at h%d\n  have k%d := C0N.WM.leaf_reg %s.T %s G phi%d (%s : ℚ) (%s : ℚ) (P := %s) (by decide +kernel) h%d' % (i, names['%d:' % i][1], i, i, i, i, Tn, sd, i, z[i], z[i + 1], names['%d:' % i][0], i) for i in range(n_)]
        L += ['have u%d := C0N.WM.leaf_regU %s.T %s G (%s : ℚ) (%s : ℚ) (%s : ℚ) %s k%d' % (i, Tn, sd, z[0], z[i], z[i + 1], 'u%d' % (i - 1) if i > 1 else 'k0', i) for i in range(1, n_)]; rt = '\n  '.join(L) + '\n  exact C0N.WM.leaf_all %s.T %s G %s' % (Tn, sd, 'u%d' % (n_ - 1) if n_ > 1 else 'k0')
    elif len(S['regs']) == 1: rt = 'have h := %s G hG%s\n  rw [lo0_eq, hi0_eq] at h\n  exact MF2N.leaf_rootC %s.T %s G phi0 (P := %s) (by decide +kernel) h' % (names['0:'][1], xb(0), Tn, sd, names['0:'][0])
    else: rt = ('have h := %s G hG' + xb(0) + '\n  have h1 := %s G hG' + xb(1) + '\n  rw [lo0_eq, hi0_eq] at h\n  rw [lo1_eq, hi1_eq] at h1\n  exact MF2N.leaf_rootC2 %s.T %s G phi0 phi1 %s (P := %s) (P\' := %s) (by decide +kernel) (by decide +kernel) h h1') % (names['0:'][1], names['1:'][1], Tn, sd, '(%s : ℚ)' % qn(S['regs'][0][1]), names['0:'][0], names['1:'][0])
    n = S.get('pieces') or len(rest) + sum(1 for _, _, w in parts for c in w if c not in '012+') // S.get('letters', 1); th = 'side_of_bottom' if rest else 'side'
    return '\n'.join('import %s.%s' % (mod, m) for m, _, _ in parts) + '\n%s\n/-! # %s.Side (%s): **SIDE %s OF THE PAIR BOX %s, EVERY LIVE LABEL, EVERY OUTER MASS**, from %d leaves on curved pieces -/\n\nnamespace %s\n\n%s\n%s\n/-- **the whole side** -/\ntheorem %s (G : ℝ → ℝ → ℝ → Prop) (hG : ∀ p0 p1 p2, G p0 p1 p2 → 0 < p2)%s : RLF1.LeafCloseDXrG 0 (KGNS.zsG %s.T %s G) (DBSWP.k0 .%s) := by\n  %s\n\nend %s\n\n#print axioms %s.%s\n' % (
        HEAD, mod, STORED[0], S['side'], S['tube'], n, mod, '\n'.join(T), eq, th, ''.join(' (hb%s : RLF1.LeafCloseDXrG 0 (MF2N.zsC %s.T %s G %s PB%s) (DBSWP.k0 .%s))' % (k, Tn, sd, rg(q), k, cls) for k, q in rest.items()), Tn, sd, cls, rt, mod, mod, th)
