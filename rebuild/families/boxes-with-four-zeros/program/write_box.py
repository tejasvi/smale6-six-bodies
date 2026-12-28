"""write_box.py DATA OUT BOX [BOX ..]: writes the Lean files ZF4.<BOX>.* of boxes with four near zeros into OUT/ZF4/<BOX>/.

What the files prove.  A box is a small set of masses (three variables, scaled into -1 .. 1) together with a region for two complex unknowns tau, delta (four real variables).  `root` says: every zero of
the two complex equations P in the box is real, or it lies near one of the listed cells.  The proof is a tree.  Its steps, one a line in DATA/<BOX>.txt.xz, in the order in which one walks down:
  C v (a)      cut the variable v (0 .. 6) at the whole number a: two subtrees follow, below a and above a
  S [(j,m)..]  make the box smaller: the variable j lies in  f_j - sum m_i G_i,  G = the four real equations over the box;  one subtree follows
  V m          no zero here: sum m_i G_i does not vanish
  E j          the box is empty in the variable j
  H i a b c    every zero in the box lies near the cell number i (a, b, c: how the sides and rows of the cell follow from the equations)
  X (C,w)      only real zeros here: matrix C and weights w for the test of the real zeros
  G i a b c (C,w)   as H, for a cell that touches the real axis: a zero on the axis is real by the test with C and w
All numbers are whole numbers; lengths count in units of 2^-40, the multipliers m in units of 2^-22.  The steps were found by a search with proposals in floating point; here only exact arithmetic is used:
the boxes along the tree are computed again from the root, the tree is cut into chunks of about K evaluations, and every chunk becomes one theorem.  Lean checks each of them by `decide`.
First line of a data file: the numbers of the box and the settings with which our files were cut."""
import sys, os, json, lzma, re, collections, threading

# ---- exact affine arithmetic: (c, a, A, r, k) is the value (c + sum a_j e_j +- r) / 2^k with |e_j| <= 1 and A >= sum |a_j|
S40 = 1 << 40; HUGE = 1 << 1023; ZERO = (0, [], 0, 0, 40)
def addl(l, m):
    if len(l) < len(m): l, m = m, l
    return [a + b for a, b in zip(l, m)] + l[len(m):]
def lift(d, f): p = 1 << d; return f[0] * p, [x * p for x in f[1]], f[2] * p, f[3] * p, f[4] + d
def add(f, g):
    if f[4] < g[4]: f = lift(g[4] - f[4], f)
    elif g[4] < f[4]: g = lift(f[4] - g[4], g)
    return f[0] + g[0], addl(f[1], g[1]), f[2] + g[2], f[3] + g[3], f[4]
def sub(f, g): return add(f, (-g[0], [-x for x in g[1]], g[2], g[3], g[4]))
def mul(f, g):
    c, a, A, r, k = f; d, b, B, s, l = g; x, y = abs(c), abs(d)
    return c * d, addl([d * u for u in a], [c * u for u in b]), x * B + y * A, A * B + (x + A + r) * s + (y + B) * r, k + l
def times(m, q, f): n = abs(m); return m * f[0], [m * x for x in f[1]], n * f[2], n * f[3], f[4] + q
def wide(f, n): return f[0], f[1], f[2], f[3] + n * (1 << (f[4] - 40)), f[4]
def cmul(f, g): return sub(mul(f[0], g[0]), mul(f[1], g[1])), add(mul(f[0], g[1]), mul(f[1], g[0]))
def horner(q, x, inner):
    if not q: return ZERO
    f = inner(q[-1])
    for a in reversed(q[:-1]): f = add(inner(a), mul(x, f))
    return f
def three(q, p):
    """a polynomial in the three real variables p, highest power first out"""
    def r1(q):
        if not q: return ZERO
        f = (q[-1], [], 0, 0, 40)
        for a in reversed(q[:-1]): g = mul(p[2], f); f = (a * (1 << (g[4] - 40)) + g[0],) + g[1:]
        return f
    return horner(q, p[0], lambda q: horner(q, p[1], r1))
def two(q, t, d):
    """a polynomial in the two complex variables t, d; its coefficients are real numbers of the kind above"""
    def r4(q):
        if not q: return ZERO, ZERO
        f = (q[-1], ZERO)
        for a in reversed(q[:-1]): g = cmul(d, f); f = (add(a, g[0]), g[1])
        return f
    if not q: return ZERO, ZERO
    f = r4(q[-1])
    for a in reversed(q[:-1]): g = cmul(t, f); h = r4(a); f = (add(h[0], g[0]), add(h[1], g[1]))
    return f

KEPT = {}          # coefficients over the three masses: most steps change only the other four variables
def shrink(P, N, l):
    """the box N after a step S with the multipliers l"""
    f = []
    for j, (a, b) in enumerate(N): m = (a + b) >> 1; w = max(b - m, m - a, 0); f.append((m, [0] * j + [w], w, 0, 40))
    key = tuple(map(tuple, N[:3])); co = KEPT.get(key)
    if co is None:
        if len(KEPT) > 2000: KEPT.clear()
        co = KEPT[key] = [[[three(a, f[:3]) for a in b] for b in P[k]] for k in 'ST']
    s, t = (two(q, (f[3], f[4]), (f[5], f[6])) for q in co); G = [wide(s[0], P['eS']), wide(s[1], P['eS']), wide(t[0], P['eT']), wide(t[1], P['eT'])]; K = max(g[4] for g in G); G = [lift(K - g[4], g) if g[4] < K else g for g in G]; N = list(N)
    for j, m in l:
        x = (0, [], 0, 0, K + 22)
        for a, g in reversed(list(zip(m, G))): x = add(times(a, 22, g), x)
        c, a, A, r, k = sub(f[j], x); d = k - 40
        if A < HUGE: c, r = c >> d, sum(abs(x >> d) for x in a + [0] * (7 - len(a))) + (r >> d) + 9
        else: c, r = 0, ((abs(c) + A + r) >> d) + 1
        N[j] = (max(N[j][0], c - r), min(N[j][1], c + r))
    return N

# ---- the data file
BR = str.maketrans('⟨⟩()', '[][]')
def read(path):
    with lzma.open(path, 'rt', encoding='utf-8') as f: head = json.loads(f.readline()); st = [l.rstrip('\n') for l in f]
    return head, st
def tree(P, root, st):
    """the tree out of its steps: ('S', text, subtree, box), ('C', text, subtree, subtree), leaves (kind, text, box)"""
    o = []; todo = [('go', root)]; i = 0          # walked with an own stack: some trees are thousands of steps deep
    while todo:
        w, N = todo.pop()
        if w == 'S': o.append(('S', N[0], o.pop(), N[1])); continue
        if w == 'C': b = o.pop(); a = o.pop(); o.append(('C', N[0], a, b, N[1], N[2])); continue
        k, x = st[i][0], st[i][1:]; i += 1
        if k == 'S': M = shrink(P, N, json.loads(x.translate(BR))); todo += [('S', (x, M)), ('go', M)]
        elif k == 'C':
            v, a = x.split(' '); v = int(v); a = int(a[1:-1]); A, B = list(N), list(N); A[v] = (N[v][0], a); B[v] = (a, N[v][1]); todo += [('C', (x, A, B)), ('go', B), ('go', A)]
        else: o.append((k, x, N))
    assert i == len(st) and len(o) == 1, 'the steps are not one tree'; return o[0]

box_ = lambda N: '[%s]' % ','.join('(%d,%d)' % tuple(a) for a in N)
HD = 'set_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n'

def chunks(t, root, K, X, R, tag='R'):
    """cuts the tree into chunks of at most about K evaluations -> [(box at the top, tree with ('L', leaf) and (tag, number of a chunk))], the last one holds the root; a listed leaf counts X, a chunk below counts R"""
    out = []
    def cut(t, N):
        k = t[0]
        if k in 'VH': return t, 1.
        if k == 'E': return t, 0.
        if k in 'XG': return ('L', t), X
        if k == 'L': return t, X
        if k in ('R', 'r'): return t, R
        if k == 'S':
            a, e = cut(t[2], t[3])
            if e + 1 > K: out.append((t[3], a)); a, e = (tag, len(out) - 1), R
            return ('S', t[1], a, t[3]), e + 1
        a, e = cut(t[2], t[4]); b, f = cut(t[3], t[5])
        if e + f > K:
            if e >= f: out.append((t[4], a)); a, e = (tag, len(out) - 1), R
            else: out.append((t[5], b)); b, f = (tag, len(out) - 1), R
        return ('C', t[1], a, b, t[4], t[5]), e + f
    a, _ = cut(t, root); out.append((root, a)); return out

def text(t):
    """-> the chunk as a Lean term, its listed leaves, the chunks below it"""
    X, R = [], []
    def see(t):
        if t[0] == 'L': X.append(t[1])
        elif t[0] in ('R', 'r'): R.append(t)
        elif t[0] == 'S': see(t[2])
        elif t[0] == 'C': see(t[2]); see(t[3])
    see(t); i = iter(range(len(X))); j = iter(range(len(X), len(X) + len(R))); o = []
    def go(t):
        k = t[0]
        if k == 'L': o.append('.L %d' % next(i))
        elif k in ('R', 'r'): o.append('.L %d' % next(j))
        elif k == 'S': o.append('.S %s (' % t[1]); go(t[2]); o.append(')')
        elif k == 'C': o.append('.C %s (' % t[1]); go(t[2]); o.append(') ('); go(t[3]); o.append(')')
        else: o.append('.%s %s' % (k, t[1]))
    go(t); return ''.join(o), X, R

def chunk(name, root, tx, X, R, xn, rn, hn, chk, sep=','):
    """the list of the leaves that are looked up and the theorem of one chunk"""
    tail = 'fun M hM => (List.mem_append.mp hM).elim (hX M) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (%s); all_goals assumption)' % ' | '.join('rfl' for _ in R) if R else 'fun M hM => hX M (by simpa using hM)'
    return 'def %s : List ND := [%s]\n' % (xn, ',\n '.join(box_(x[2]) for x in X)), 'theorem %s {XD XE : Type} (Q : Tst XD XE) (hX : ∀ M ∈ %s, Good P Q M)%s : Good P Q %s :=\n  %s (NL := %s ++ [%s])\n (%s)\n (by decide +kernel) Q (%s)\n' % (name, xn, ''.join(' (%s : Good P Q %s)' % z for z in zip(hn, rn)), root, chk, xn, sep.join(rn), tx, tail)
def glue(g, root, c, X, R): return 'theorem %s : Good P Q %s := %s Q (%sfun _ h => absurd h (List.not_mem_nil)%s)%s' % (g, root, c, ''.join('List.forall_mem_cons.mpr ⟨%s, ' % x for x in X), '⟩' * len(X), ''.join(' ' + r for r in R))

def write_box(data, out, box):
    d, st = read('%s/%s.txt.xz' % (data, box)); s = d['settings']; ns = 'ZF4.' + box; P = dict(S=json.loads(d['S']), T=json.loads(d['T']), eS=d['eS'], eT=d['eT']); T = tree(P, [tuple(a) for a in d['root']], st); files = {}
    fast = s['fast']; PM, XPM = s['chunks_a_file'], s['leaves_a_file']; pre = 'FZ.' if fast else ''; axioms = lambda n: '#print axioms %s.%s' % (ns, n)
    def put(m, imp, what, body, end='', by='write_box.py'): files[m] = '%s\n\n%s\n/-! # %s.%s (generated by %s): %s -/\n\nnamespace %s\n\n%s\nend %s\n%s' % ('\n'.join('import ' + i for i in imp), HD, ns, m, by, what, ns, body, ns, end)
    put('Dat', ['ZF4.TreeV5'], 'low forms and cells of the four-zero box; the used cells, their numbers in the list of cells: `num`', 'def cells : List Cel := [%s]\n\ndef num : List ℕ := [%s]\n\ndef P : Prob := ⟨%s,\n %s,\n %d, %d, cells⟩\n' % (',\n '.join(d['cells']), ', '.join(map(str, d['num'])), d['S'], d['T'], d['eS'], d['eT']))
    put('Reg', [ns + '.Dat', 'FMXQ.RegF1' if fast else 'FMXQ.RegV5'], 'the numbers `B` of the four-zero box, the same box `Bc` with its polynomials cut short (`cut`, for FMXQ.zer_cut) and the tests of the real zeros on `Bc` (%s)' % ('FMXQ.RegF1' if fast else 'FMXQ.RegV5'),
        'open FMXQ\n\ndef B : BoxN := %s\n\ndef Uc : Un ZF4.N5 := %s\ndef ec : Un ℕ := %s\ndef Bc : BoxN := cutB B Uc ec\ntheorem cut : cutOK B Uc ec = true := by decide +kernel\n\ndef Q : Tst XD XD := ⟨%sXT Bc, %sXT0 Bc, fun _ => false⟩\n' % (d['B'], d['Uc'], d['ec'], pre, pre), '\n%s\n' % axioms('cut'))
    CH = chunks(T, [tuple(a) for a in d['root']], s['K'], s['leaf'], s['below']); TX = [text(t) for _, t in CH]; top = len(CH) - 1; roots = lambda a, b: ''.join('def N%d : ND := %s\n' % (c, box_(CH[c][0])) for c in range(a, b))
    if s['roots_a_file']:
        q = s['roots_a_file']; nd = []
        for a in range(0, len(CH), q): b = min(a + q, len(CH)); nd.append('Nd%d' % (a // q)); put(nd[-1], ['ZF4.TreeV5'], '`N<k>` = root of chunk `k` of the tree, %d to %d' % (a, b - 1), roots(a, b))
        files['Nodes'] = '%s\n\n/-! # %s.Nodes (generated by write_box.py): all roots `N<k>` of the chunks of the tree -/\n' % ('\n'.join('import %s.%s' % (ns, m) for m in nd), ns)
    else: put('Nodes', ['ZF4.TreeV5'], '`N<k>` = root of chunk `k` of the tree', roots(0, len(CH)))
    # the listed leaves, each with its own test
    LS = [(c, i, x) for c in range(len(CH)) for i, x in enumerate(TX[c][1])]; xm = []; where = {}
    for m in range(0, len(LS), XPM):
        q = LS[m:m + XPM]; xm.append('X%d' % (m // XPM)); o = []
        for c, i, x in q:
            where['x%d_%d' % (c, i)] = xm[-1]
            if x[0] == 'X': r = 'good_X %s (by decide +kernel)' % x[1]
            else: k = x[1].rindex(' ('); r = '%sgood_H0 %s (some %s) (by decide +kernel)' % (pre, x[1][:k], x[1][k + 1:])
            o.append('theorem x%d_%d : Good P Q %s :=\n  %s\n' % (c, i, box_(x[2]), r))
        put(xm[-1], [ns + '.Reg'], 'nodes with only real zeros (or near a cell that touches the real axis)', '\n'.join(o), '\n%s\n' % '\n'.join(axioms('x%d_%d' % (c, i)) for c, i, _ in q))
    if s.get('small'):
        # smaller chunks for the walk; the theorems of the listed leaves keep the names of the first cut
        name = {}; [name.__setitem__(box_(x[2]), 'x%d_%d' % (c, i)) for c, i, x in LS]; SM = chunks(T, [tuple(a) for a in d['root']], s['small']['K'], s['leaf'], s['below']); TS = [text(t) for _, t in SM]; RT = [box_(N) for N, _ in SM]; q = s['small']['chunks_a_file']; sm = []; g = []
        for a in range(0, len(SM), q):
            b = min(a + q, len(SM)); sm.append('S%d' % (a // q)); o = []
            for c in range(a, b): tx, X, R = TS[c]; h, th = chunk('sc%d' % c, RT[c], tx, X, R, 'sX%d' % c, [RT[r[1]] for r in R], ['h%d' % r[1] for r in R], pre + 'good_of_chk', ', '); o.append('/-- the nodes of the small chunk %d that need the tests of the real zeros -/\n%s%s' % (c, h, th))
            put(sm[-1], [ns + '.Dat'], 'the tree of the places, small chunks %d to %d' % (a, b - 1), '\n'.join(o), '\n%s\n' % '\n'.join(axioms('sc%d' % c) for c in range(a, b)))
        put('JoinS', ['%s.%s' % (ns, m) for m in ['Nodes'] + sm + xm], '**every zero of the four-zero box `%s` is real or lies near a cell** (`good_flat` over all small chunks and the listed nodes `x<k>_<i>` of the modules .X<m>)' % box,
            '%s\n\ntheorem root : Good P Q N%d := sg%d\n' % ('\n'.join(glue('sg%d' % c, RT[c], 'sc%d' % c, [name[box_(x[2])] for x in TS[c][1]], ['sg%d' % r[1] for r in TS[c][2]]) for c in range(len(SM))), top, len(SM) - 1), '\n%s\n' % axioms('root'))
        return save(out, box, files)
    # the chunks, PM a file; some files are cut into single chunks, and a chunk with hundreds of listed leaves is cut once more (the kernel walks the list of leaves from its head at every lookup)
    tm = []; single = s.get('single', []); again = s.get('again'); G = {c: [glue('g%d' % c, 'N%d' % c, 'c%d' % c, ['x%d_%d' % (c, i) for i in range(len(TX[c][1]))], ['g%d' % r[1] for r in TX[c][2]])] for c in range(len(CH))}
    timp = ['ZF4.TreeF1'] * fast + [ns + '.Dat', ns + '.Nodes']
    def part(c): tx, X, R = TX[c]; return '/-- the nodes of chunk %d that need the tests of the real zeros -/\n%s\n%s' % ((c,) + chunk('c%d' % c, 'N%d' % c, tx, X, R, 'X%d' % c, ['N%d' % r[1] for r in R], ['h%d' % r[1] for r in R], pre + 'good_of_chk'))
    for a in range(0, len(CH), PM):
        b = min(a + PM, len(CH)); m = 'T%d' % (a // PM); what = 'the tree of the places, chunks %d to %d' % (a, b - 1)
        if a // PM not in single: tm.append(m); where.update(('c%d' % c, m) for c in range(a, b)); put(m, timp, what, '\n'.join(part(c) for c in range(a, b)), '\n%s\n' % '\n'.join(axioms('c%d' % c) for c in range(a, b))); continue
        for c in range(a, b):
            mc = '%s_%d' % (m, c - a)
            if again and again['chunk'] == c: tm += split_again(c, mc, CH[c], again, G, files, ns, timp, where, axioms); continue
            tm.append(mc); where['c%d' % c] = mc; put(m, timp, what, part(c), '\n%s\n' % axioms('c%d' % c)); files[mc] = files.pop(m)
    if s.get('join'): join_parts(ns, box, G, top, where, s['join'], files); return save(out, box, files)
    put('Join', ['%s.%s' % (ns, m) for m in tm + xm], '**every zero of the four-zero box `%s` is real or lies near a cell** (`good_flat` over all chunks and listed nodes)' % box, '%s\n\ntheorem root : Good P Q N%d := g%d\n' % ('\n'.join(l for c in range(len(CH)) for l in G[c]), top, top), '\n%s\n' % axioms('root')); return save(out, box, files)

def split_again(c, m, ch, again, G, files, ns, timp, where, axioms):
    """one chunk cut once more: its sub-chunks c<c>_<q> in the files m + s<i>, the last one is c<c>t"""
    N0, t0 = ch; num = {id(x): i for i, x in enumerate(text(t0)[1])}; SUB = chunks(t0, N0, again['K'], again['leaf'], again['below'], 'r'); n = len(SUB); nm = lambda q: 't' if q == n - 1 else '_%d' % q; root = lambda q: 'N%d' % c if q == n - 1 else 'N%d_%d' % (c, q); mods = []; o, pr = [], []; g = []; q0 = again['chunks_a_file']
    files[m + 'n'] = 'import ZF4.TreeV5\n\n%s\n/-! # %s.%sn (generated by write_box.py): roots of the sub-chunks of chunk %d -/\n\nnamespace %s\n\n%s\nend %s\n' % (HD, ns, m, c, ns, ''.join('def %s : ND := %s\n' % (root(q), box_(SUB[q][0])) for q in range(n - 1)), ns)
    for q, (N, t) in enumerate(SUB):
        tx, X, R = text(t); f = lambda h: ['%s%d' % (h, r[1]) if r[0] == 'R' else '%s%d_%d' % (h, c, r[1]) for r in R]; h, th = chunk('c%d%s' % (c, nm(q)), root(q), tx, X, R, 'X%d%s' % (c, nm(q)), f('N'), f('h'), 'FZ.good_of_chk'); o += [h, th]; pr.append(axioms('c%d%s' % (c, nm(q)))); g.append(glue('g%d%s' % (c, '' if q == n - 1 else nm(q)), root(q), 'c%d%s' % (c, nm(q)), ['x%d_%d' % (c, num[id(x)]) for x in X], f('g')))
        if len(pr) >= q0 or q == n - 1: k = '%ss%d' % (m, len(mods)); mods.append(k); files[k] = '%s\n%s\n%s\n/-! # %s.%s (generated by write_box.py): chunk %d cut again -/\n\nnamespace %s\n\n%s\nend %s\n\n%s\n' % ('\n'.join('import ' + i for i in timp), 'import %s.%sn\n' % (ns, m), HD, ns, k, c, ns, '\n'.join(o), ns, '\n'.join(pr)); o, pr = [], []
    G[c] = g; return mods

def join_parts(ns, box, G, top, where, j, files):
    """the last glue in parts: whole subtrees of about j['size'] theorems in the files J<i>, the rest and `root` in Join"""
    th = [l for c in sorted(G) for l in G[c]]; name = lambda l: l.split(' ', 2)[1]; ref = {name(l): re.findall(r'(?<![\w.])g\w+', l.split(':=', 1)[1]) for l in th}; par = {x: n for n in ref for x in ref[n]}; size, own = {}, {}; order = [name(l) for l in th]
    for n in order:
        size[n] = 1 + sum(size[x] for x in ref[n] if x not in own)
        if size[n] >= j['size'] and n in par: own[n] = len(own)
    at = {}
    for n in reversed(order): at[n] = own[n] if n in own else at[par[n]] if n in par else -1
    F = collections.defaultdict(list); I = collections.defaultdict(set)
    for l in th:
        n = name(l); w = at[n]; F[w].append(l); I[w] |= {'%s.%s' % (ns, where[x]) for x in re.findall(r'(?<![\w.])[cx]\d+\w*', l.split(':=', 1)[1])} | {'%s.J%d' % (ns, at[x]) for x in ref[n] if at[x] != w}
        if w < 0 or w >= j['import_tests_from']: I[w].add(ns + '.Reg')          # `Q` stands there; a part without listed leaves has no other way to it
    key = lambda m: (re.sub(r'\d+.*', '', m), int(re.search(r'(\d+)\w*$', m).group(1)) if re.search(r'\d+\w*$', m) else 0, m)
    for w in F: m = 'Join' if w < 0 else 'J%d' % w; files[m] = '%s\n\n%s\n/-! # %s.%s (generated by write_box.py): `g<k>` = chunk `k` of the tree of the four-zero box `%s` is good%s -/\n\nnamespace %s\n\n%s\n%s\nend %s\n%s' % ('\n'.join('import ' + i for i in sorted(I[w], key=key)), HD, ns, m, box, '' if w < 0 else ' (a part of the tree)', ns, '\n'.join(F[w]), '\ntheorem root : Good P Q N%d := g%d\n' % (top, top) if w < 0 else '', ns, '\n#print axioms %s.%s\n' % (ns, 'root' if w < 0 else name(F[w][-1])))

def save(out, box, files):
    p = '%s/ZF4/%s' % (out, box); os.makedirs(p, exist_ok=True)
    for m, t in files.items():
        with open('%s/%s.lean' % (p, m), 'w', encoding='utf-8') as f: f.write(t)
    print('ZF4.%s: %d files' % (box, len(files)), flush=True)

if __name__ == '__main__':
    sys.setrecursionlimit(1000000); threading.stack_size(1 << 29); fault = []
    def run():
        try:
            for b in sys.argv[3:]: write_box(sys.argv[1], sys.argv[2], b)
        except BaseException: fault.append(1); raise
    t = threading.Thread(target=run); t.start(); t.join(); sys.exit(1 if fault else 0)
