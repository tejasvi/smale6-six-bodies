"""forms.py: a file of the three families as a form (text with marks) and a few data; cut() takes a text apart, glue() writes it again.

Marks (the texts hold no '~'):  ~M module without D / K.. ending, ~U the same with '_', ~E ending (D, K05, K900 or empty), ~e the number of a check file, ~n certificate, ~u its base, ~c its number, ~l lift, ~i number of the place, ~j three digits of it,
~N number of places, ~w path as in the head, ~q path as a list, ~B the blocks (leaves, trees, checks), ~T tree over the blocks, ~K the proof over the blocks, ~A ~V ~Q the same for the face s = 1, ~1 ~2 the two bounds, ~x a line of numbers (kept in the data), ~g the import lines of the check files, ~G their number;
marks of the numbers a caller gives: ~p ~h box, ~r ~s radii, ~o ~y root and inverse, ~d ~P polynomials, ~R ~I fine radii;
marks of lists that follow from the rest: ~H ~J the lines that ask for the axioms of all checks (h, g), ~O of all closing theorems, ~D numbers of the places
"""
import re

SEP = '\x1f'; END = '\x1c'             # END closes the text of an other leaf inside a code
HEAD = re.compile(r'/-! place (\d+) of (\S+)_data \((\S+)\), lift ([AB]), path (\S*) -/')
PLACE = re.compile(r'^/-! place \d+ of .*?^end [^\n]*$', re.M | re.S)
SO = r'((?:set_option [^\n]* in\n)*)'


def regex(l, t, h, ty, env):
    return re.compile(SO + r'noncomputable def %s(\d+)_(\d+) : (\S+) := ([^\n]*)\n|' % l + SO + r'noncomputable def %s(\d+) : (%s) := ([^\n]*)\n|' % (t, ty) + SO + r'theorem %s(\d+) : ([^\n]*?) %s\11 %s( = true := [^\n]*)\n' % (h, t, env))


# the two kinds of blocks: names of a leaf, a tree, a check; how a leaf stands in the sum; marks of the form
KA = dict(l='a', t='s', h='h', inj='(Sum.in%s %s)', re=regex('a', 's', 'h', r'PHZF\.ATree (?:\(.*\)|\S+) CFEL\.LeafEL|DSgn\.FaceMix\.MTree (?:\(.*\)|\S+)', r'(\(*env0\S*(?: \(cres K7 \d \w+\)\)*(?:\.map)?)*) ((?:\(fmp \d \w+ )*F0\)*|\(if \(\d : ℕ\) = 2 then [^\n]*\))'))
KF = dict(l='f', t='u', h='g', inj='(.in%s %s)', re=regex('f', 'u', 'g', r'PHZF\.FTree (?:\(.*\)|\S+)', r'(\(*F0\S*(?: \(cres K7 \d \w+\)\)*(?:\.map)?)*)()'))
SPLITS = {'PHZF.ATree': '(PHZF.chkA_split K7 K7_lok (by decide) %s %s)', 'DSgn.FaceMix.MTree': '(DSgn.FaceMix.chkM_split K7 K7_lok (by decide) %s %s)', 'PHZF.FTree': '(PHZF.chkF_split K7 (by decide) %s %s)'}
CTOR = {'x': 'x', 'z': 'z1', 'y': 'y'}; ROTC = {'x': 'x', 'z1': 'z', 'y': 'y'}
def sum_of(ty): q = ty.split(' ', 1)[1]; return q[:-len(' CFEL.LeafEL')] if ty.startswith('PHZF.ATree ') else q


LONG = re.compile(r'\d{12}')


def path_of(w): return tuple((int(q[0]), q[1] == '+') for q in w.split(',')) if w else ()
def path_text(p): return ','.join('%d%s' % (a, '-+'[b]) for a, b in p)
def path_list(p): return '[' + ', '.join('(%d, %s)' % (a, 'true' if b else 'false') for a, b in p) + ']'


def env_text(p, y='env0'):
    for k, (a, b) in enumerate(p): y = '(%s.map (cres K7 %d %s))' % (y, a, 'true' if b else 'false')
    return y


def fmp_text(p):
    y = 'F0'
    for a, b in p: y = '(fmp %d %s %s)' % (a, 'true' if b else 'false', y)
    return y


def num(j0, r):
    """number of block r: counted from j0, or out of the list j0"""
    return j0 + r if isinstance(j0, int) else j0[r]


def if_text(p):
    """the same written out, in the older files"""
    y = 'F0'
    for a, b in p: y = '(if (%d : ℕ) = 2 then %s else %s.map (cres K7 %d %s))' % (a, y, y, a, 'true' if b else 'false')
    return y


def ty_paths(ty):
    """leaf type -> how a leaf of it stands in the sum type; a type that stands there again is called <type>#2"""
    out = {}

    def put(y, w):
        n = 1
        while y + ('#%d' % n if n > 1 else '') in out: n += 1
        out[y + ('#%d' % n if n > 1 else '')] = w

    def go(i, w):
        if ty[i] != '(':
            j = i
            while j < len(ty) and ty[j] not in ' )': j += 1
            put(ty[i:j], w); return j
        k = go_probe(i + 1); op = ty[k + 1]
        if op == '×':
            m = go_probe(k + 3); put(ty[i:m + 1], w); return m + 1
        j = go(i + 1, w + 'l'); assert ty[j:j + 3] == ' ⊕ ', ty[j:j + 5]; j = go(j + 3, w + 'r'); assert ty[j] == ')'; return j + 1

    def go_probe(i):
        if ty[i] != '(':
            while i < len(ty) and ty[i] not in ' )': i += 1
            return i
        d = 0
        while True:
            d += (ty[i] == '(') - (ty[i] == ')'); i += 1
            if d == 0: return i
    go(0, ''); return out


def wrap(w, x, inj='(Sum.in%s %s)'):
    for c in reversed(w): x = inj % (c, x)
    return x


def tree_read(w, j, l='a'):
    """text of a tree over leaves a<j>_0, a<j>_1 ..  ->  preorder code: digits = halvings, t = sign of the first kind, x / z / y = leaf, other leaves [text]"""
    out, i, n = [], 0, 0
    st = [w]

    def go(i):
        nonlocal n
        if w.startswith('.t1', i): out.append('t'); return i + 3
        if w.startswith('(.split ', i):
            out.append(w[i + 8]); i = go(i + 10); assert w[i] == ' '; i = go(i + 1); assert w[i] == ')'; return i + 1
        d, k = 0, i
        while True:
            d += (w[k] == '(') - (w[k] == ')'); k += 1
            if d == 0: break
        q = w[i:k]; a = re.findall(r'\b%s%d_(\d+)\b' % (l, j), q)
        if a:
            assert [int(z) for z in a] == list(range(n, n + len(a))); m = re.fullmatch(r'\(\.(x|z1|y) (.*)\)', q); assert m, q[:80]; n += len(a); out.append(ROTC[m[1]] + str(len(a))); out.append(None); st.append(m[2])
        else: out.append('[' + q + ']')
        return k
    i = go(0); assert i == len(w), w[i:i + 40]; return out, st[1:]


def t_read(w, t='s'):
    """tree over s0, s1, ..: preorder code with s"""
    out, n, i = [], 0, 0; L = len(w)

    def go(i):
        nonlocal n
        m = re.compile(t + r'(\d+)').match(w, i)
        if m: assert int(m[1]) == n; n += 1; out.append('s'); return m.end()
        assert w.startswith('(.split ', i), w[i:i + 30]; out.append(w[i + 8]); i = go(i + 10); assert w[i] == ' '; i = go(i + 1); assert w[i] == ')'; return i + 1
    i = go(0); assert i == L; return ''.join(out)


def t_text(c, t='s', h='h', sp=SPLITS['PHZF.ATree']):
    """(tree text, proof text, paths of s0, s1, ..) from the preorder code"""
    P, n, i = [], 0, 0

    def go(p):
        nonlocal n, i
        k = c[i]; i += 1
        if k == 's': P.append(tuple(p)); n += 1; return '%s%d' % (t, n - 1), '%s%d' % (h, n - 1)
        a, b = go(p + [(int(k), False)]); a2, b2 = go(p + [(int(k), True)]); return '(.split %s %s %s)' % (k, a, a2), sp % (b, b2)
    y = go([]); assert i == len(c); return y[0], y[1], P


def s_paths(c):
    """preorder code of a sub-tree -> [(path, mark, text of an other leaf)] of its leaves"""
    out, i = [], 0

    def go(p):
        nonlocal i
        k = c[i]; i += 1
        if k in '012': go(p + ((int(k), False),)); go(p + ((int(k), True),)); return
        if k == '[':
            e = c.index(END, i); out.append((p, '[', c[i:e])); i = e + 1; return
        out.append((p, k, None))
    go(()); assert i == len(c), c[i:]; return out


def space(M, h): n = h['n']; u, c = n.rsplit('.', 1); return '%s.%s_%s%s.S%03d' % (M.split('.')[0], u.replace('MixTMCert', '', 1), c, h['l'], int(h['i']))


def lists(M, PL):
    """the lists that follow from the places and the numbers of their blocks: mark -> text in the form"""
    ax = lambda q, t: ''.join('#print axioms ~S.%s%d\n' % (t, j) for j in range(*q)) if q and q[1] > q[0] else ''; one = len(PL) == 1  # noqa: E731
    return {'~H': ax(PL[0].get('cB'), 'h') if one else '', '~J': ax(PL[0].get('cA'), 'g') if one else '', '~O': ''.join('#print axioms %s.ok\n' % space(M, h) for h in PL[:-1]) + '#print axioms ~S.ok\n', '~D': ' '.join(str(h['i']) for h in PL)}


def short(form, M, N, PL):
    """form with marks in place of the lists"""
    L = lists(M, PL); S = form.split(SEP); S[0] = S[0].replace('places %s of %s,' % (L['~D'], N), 'places ~D of ~N,')
    for k in ('~H', '~J', '~O'):
        if L[k] and S[-1].count(L[k]) == 1: S[-1] = S[-1].replace(L[k], k)
    return SEP.join(S)


def long(form, M, N, PL):
    if not re.search('~[HJOD]', form): return form
    L = lists(M, PL); return re.sub('~[HJOD]', lambda m: L[m[0]], form)


class Other(Exception):
    """the file does not have the known form"""


def blocks_cut(q, K):
    """text of the blocks -> (forms of a leaf, a tree, a check; sum type; first number; [[(code, leaves)] ..], check words) or Other"""
    pos, fl, fs, fh, ty, B, cur, js, chk, old = 0, None, None, None, None, [], [], [], None, None
    while pos < len(q):
        m = K['re'].match(q, pos)
        if not m: raise Other('block at %r' % q[pos:pos + 60])
        e = m.end(); nl = '\n' if q[e:e + 1] == '\n' else ''; pos = e + len(nl)
        if m[2] is not None:
            j, k = int(m[2]), int(m[3]); f = (m[1], nl)
            if fl not in (None, f): raise Other('leaf form')
            fl = f; cur.append((m[4], m[5]))
            if k != len(cur) - 1: raise Other('leaf number')
            jl = j
        elif m[7] is not None:
            j = int(m[7]); f = (m[6], nl)
            if fs not in (None, f) or ty not in (None, m[8]): raise Other('tree form')
            fs, ty = f, m[8]
            if cur and jl != j: raise Other('tree number')
            code, W = tree_read(m[9], j, K['l']); TP = ty_paths(sum_of(ty)); c, i, w = [], 0, 0; nm = K['l'] + '%d_%d'
            for z in code:
                if z is None: continue
                if z[0] in 'xzy':
                    n = int(z[1:]); T = [t for t, _ in cur[i:i + n]]; key = T[0] if n == 1 else '(' + ' × '.join(T) + ')'; tx = nm % (j, i) if n == 1 else '(' + ', '.join(nm % (j, i + r) for r in range(n)) + ')'
                    if n == 1: key = next((q for q in (key, key + '#2', key + '#3') if q in TP and wrap(TP[q], tx, K['inj']) == W[w]), key); cur[i] = (key, cur[i][1])
                    if key not in TP or wrap(TP[key], tx, K['inj']) != W[w]: raise Other('place of a leaf in the sum')
                    c.append(z[0]); i += n; w += 1
                else: c.append(z if z[0] != '[' else z[:-1] + END)
            if i != len(cur): raise Other('leaves without a tree')
            js.append(j)
            B.append([''.join(c), cur, None]); cur = []
        else:
            j = int(m[11]); f = (m[10], nl)
            if not B or j != js[-1] or cur or B[-1][2] is not None: raise Other('check without a tree')
            p = tuple((int(a), b == 'true') for a, b in re.findall(r'cres K7 (\d) (\w+)', m[13]))
            if K['l'] == 'a' and p and m[14][:3] == '(if':
                if old is False or (env_text(p), if_text(p)) != (m[13], m[14]): raise Other('path')
                old = True
            elif (env_text(p), fmp_text(p)) != (m[13], m[14]) if K['l'] == 'a' else env_text(p, 'F0') != m[13]: raise Other('path')
            elif p:
                if old: raise Other('path')
                old = False
            if pos == len(q) and fh is not None and fh != f: f = (f[0], fh[1]); end = nl
            else: end = None
            if fh not in (None, f) or chk not in (None, (m[12], m[15])): raise Other('check form')
            fh, chk = f, (m[12], m[15]); B[-1][2] = p; last = nl if end is None else end
    if cur or not B or B[-1][2] is None: raise Other('open block')
    j0 = js[0] if js == list(range(js[0], js[0] + len(js))) else js
    if len(B) == 1: fh = (fh[0], '\n')
    if old: chk = chk + ('if',)
    return dict(fl=fl or ('', ''), fs=fs, fh=fh, last=last, chk=chk, ty=ty, j0=j0), B


def blocks_glue(f, B, body, K):
    """text of the blocks; body(i, k) = text of leaf k of block i"""
    o, TP, ty, j0 = [], ty_paths(sum_of(f['ty'])), f['ty'], f['j0']; n = len(B); nm = K['l'] + '%d_%d'
    for i, (code, types, path) in enumerate(B):
        j = num(j0, i); k = 0; y = []; pos = 0
        for r, t in enumerate(types): o.append('%snoncomputable def %s%d_%d : %s := %s\n%s' % (f['fl'][0], K['l'], j, r, t.split('#')[0], body(i, r), f['fl'][1]))

        def go():
            nonlocal pos, k
            c = code[pos]; pos += 1
            if c in '012': a = go(); b = go(); return '(.split %s %s %s)' % (c, a, b)
            if c == 't': return '.t1'
            if c == '[': e = code.index(END, pos); q = code[pos:e]; pos = e + 1; return q
            m = 2 if types[k] == 'PHZF.LfKa' else 1; key = types[k] if m == 1 else '(' + ' × '.join(types[k:k + m]) + ')'; x = nm % (j, k) if m == 1 else '(' + ', '.join(nm % (j, k + r) for r in range(m)) + ')'; k += m; return '(.%s %s)' % (CTOR[c], wrap(TP[key], x, K['inj']))
        o.append('%snoncomputable def %s%d : %s := %s\n%s' % (f['fs'][0], K['t'], j, ty, go(), f['fs'][1])); o.append('%stheorem %s%d : %s %s%d %s%s\n%s' % (f['fh'][0], K['h'], j, f['chk'][0], K['t'], j, env_text(path) + ' ' + (if_text if len(f['chk']) > 2 else fmp_text)(path) if K['l'] == 'a' else env_text(path, 'F0'), f['chk'][1], f['fh'][1] if i < n - 1 else f['last']))
    return ''.join(o)


def with_places(M, files):
    """files that were cut out of a longer one do not say to which place they belong; the line is put in front of their namespace (with \\x02 at its end, without() takes it out again)"""
    L = {}
    for t in files.values():
        for h in HEAD.finditer(t): L[space(M, dict(n=h[2], l=h[4], i=h[1]))] = h[0]
    for t in () if L else files.values():                    # no such line in any part: the theorem hct names certificate and path
        for m in re.finditer(r'^namespace (\S+?_c\d+([AB])\.S(\d+))$(.*?)^end \1$', t, re.M | re.S):
            q = re.search(r'^theorem hct : \S+ \S+ \S+ \S+ 6 (MixTMCert\S+)_nw\.1 p_nw\.1 \[([^\]]*)\] ', m[4], re.M)
            if q: L[m[1]] = '/-! place %d of %s_data (%s), lift %s, path %s -/' % (int(m[3]), q[1], q[1], m[2], ','.join('%s%s' % (a, '+' if b == 'true' else '-') for a, b in re.findall(r'\((\d), (\w+)\)', q[2])))
    return {e: t if HEAD.search(t) else re.sub(r'^namespace (\S+)$', lambda m: L[m[1]] + '\x02\n' + m[0] if m[1] in L else m[0], t, flags=re.M) for e, t in files.items()}


def without(t): return re.sub(r'^[^\n]*\x02\n', '', t, flags=re.M) if '\x02' in t else t


def cut(name, t, marks=None, me=None):
    """(form, data) of the text t of the module name; glue(form, data) = t"""
    if '~' in t or SEP in t: raise Other('mark in the text')
    m = re.fullmatch(r'([A-Z]+\d+\.E\d+[a-z]*(?:s\d+)?)((?:D|B|Z|[KPF]\d+)?)', name)
    if not m and not me: raise Other('name')
    M, E = me or m.groups(); G = dict(M=M, E=E); PL = []; o, last = [], 0

    ks = re.findall(r'^import %s(K\d+)$' % re.escape(M), t, re.M); G['K'] = [int(k[1:]) for k in ks if int(k[1:]) < 900]; kt = ''.join('import %sK%02d\n' % (M, k) for k in range(len(G['K']))); G['K'] = len(G['K']) if G['K'] == list(range(len(G['K']))) and G['K'] and kt in t else 0; nk = len(ks)

    pn = len(re.findall(r'^import %s(P\d+)$' % re.escape(M), t, re.M)); pt = ''.join('import %sP%02d\n' % (M, k) for k in range(pn)); G['z'] = pn if pn and pt in t else 0
    qn = len(re.findall(r'^import %s(q\d+)$' % re.escape(M), t, re.M)); qt = ''.join('import %sq%02d\n' % (M, k) for k in range(qn)); G['q'] = qn if qn and qt in t else 0; qt1 = ''.join('import %sq%d\n' % (M, k) for k in range(qn)); G['Q'] = qn if qn > 9 and not G['q'] and qt1 in t else 0

    def common(s):
        if G['K']: s = s.replace(kt, '~g').replace(' and %d parts of the tree' % nk, ' and ~G parts of the tree'); G['k'] = nk
        if G['z']: s = s.replace(pt, '~z')
        if G['q']: s = s.replace(qt, '~Z')
        if G['Q']: s = s.replace(qt1, '~Y')
        s = s.replace(M.replace('.', '_'), '~U').replace(M, '~M')
        if E: s = s.replace('~M' + E, '~M~E')
        if E[:1] in ('K', 'F'): s = re.sub(r', part %s of the tree' % E[1:], ', part ~e of the tree', s)
        return s
    nof = re.search(r'^/-! \S+ \(GENERATED[^\n]*?: the hard lift (\S+) ([AB]), place (\d+) of (\d+)', t, re.M); G['N'] = nof[4] if nof else ''
    nof = re.search(r'^/-! \S+ \(GENERATED[^\n]*?: the hard lift \S+ [AB], places [\d ]+ of (\d+),', t, re.M); G['N'] = nof[1] if nof else G['N']

    def names(s, h):
        n = h['n']; u, c = n.rsplit('.', 1); b = u.replace('MixTMCert', '', 1); ns = '%s.%s_%s%s.S%03d' % (M.split('.')[0], b, c, h['l'], int(h['i'])); s = s.replace(ns, '~S').replace(n, '~n').replace('MixTMCensus' + b + '\n', '~C\n'); s = s.replace(u + '.', '~u.')
        if G['N']: s = re.sub(r'place %s of %s\b' % (h['i'], G['N']), 'place ~i of ~N', s)
        return re.sub(r'place %s of' % h['i'], 'place ~i of', s)
    for m in PLACE.finditer(t):
        q = m[0]; h_ = HEAD.match(q)
        if not h_ or h_[2] != h_[3]: raise Other('head of the place')
        h = dict(i=h_[1], n=h_[2], l=h_[4], w=h_[5]); p = path_of(h['w'])
        if path_text(p) != h['w']: raise Other('path text')
        for y, k in (marks(h, q) if marks else ()): q = q.replace(y, k)
        for K, B, mk in ((KA, 'B', '~B'), (KF, 'A', '~A')):
            bl = list(K['re'].finditer(q)); h[B] = None
            if bl:
                a, b = bl[0].start(), bl[-1].end()
                if q[b:b + 1] == '\n': b += 1
                if q[b:b + 4] == 'end ' and q[b - 2:b] == '\n\n': b -= 1
                h['f' + B], h[B] = blocks_cut(q[a:b], K); h['c' + B] = (h['f' + B]['j0'], h['f' + B]['j0'] + len(h[B])) if isinstance(h['f' + B]['j0'], int) else None; q = q[:a] + mk + q[b:]
        for K, B, T, d, mt, mp in ((KA, 'B', 'T', 't', '~T', '~K'), (KF, 'A', 'V', 'u', '~V', '~Q')):
            tm = re.search(r'^((?:~[BA])*(?:set_option [^\n]* in\n)*noncomputable def %s : )(PHZF\.ATree (?:\(.*\)|\S+) CFEL\.LeafEL|DSgn\.FaceMix\.MTree (?:\(.*\)|\S+)|PHZF\.FTree (?:\(.*\)|\S+))( := )([^\n]*)$' % d, q, re.M)
            if not tm: continue
            h[T] = t_read(tm[4], K['t']); y = t_text(h[T], K['t'], K['h'], SPLITS[tm[2].split(' ')[0]]); q = q[:tm.start(4)] + mt + q[tm.end(4):]
            if h[B] and tm[2] != h['f' + B]['ty']: raise Other('sum of the whole tree')
            h['s' + T] = tm[2].split(' ')[0]
            if q.count(y[1]) == 1 and len(y[2]) > 1: q = q.replace(y[1], mp)
        q = q.replace(path_list(p), '~q') if len(p) > 1 else q; q = names(common(q), h); q = q.replace('lift %s, path %s -/' % (h['l'], h['w']), 'lift ~l, path ~w -/'); X = []; L = q.split('\n')
        for i, l in enumerate(L):
            if LONG.search(l) or l.startswith('noncomputable def f_r'):
                z = re.match(r'(.*?:= |  |.*?p_nw\.2 |.*?q_nw\.2 )?(.*)$', l); X.append(z[2]); L[i] = (z[1] or '') + '~x'
        h['X'] = X; q = '\n'.join(L); o.append((t[last:m.start()], None)); o.append((q, h)); PL.append(h); last = m.end()
    o.append((t[last:], None))
    if not PL: raise Other('no place')
    form = SEP.join(names(common(s), PL[0] if i == 0 else PL[min((i - 1) // 2, len(PL) - 1)]) if h is None else s for i, (s, h) in enumerate(o)); G['P'] = PL
    form = short(form, M, G['N'], PL)
    if marks is None and glue(form, G) != t: raise Other('not the same text')
    return form, G


def glue(form, G, body=None, vals=None):
    M, E = G['M'], G['E']; PL = G['P']; S = long(form, M, G['N'], PL).split(SEP); o = []

    def names(s, h):
        n = h['n']; u, c = n.rsplit('.', 1); b = u.replace('MixTMCert', '', 1); ns = '%s.%s_%s%s.S%03d' % (M.split('.')[0], b, c, h['l'], int(h['i']))
        if '~g' in s: s = s.replace('~g', ''.join('import %sK%02d\n' % (M, k) for k in range(G['K'])))
        if '~G' in s: s = s.replace('~G', str(G['k']))
        if '~z' in s: s = s.replace('~z', ''.join('import %sP%02d\n' % (M, k) for k in range(G.get('z') or G['K'])))
        if '~Z' in s: s = s.replace('~Z', ''.join('import %sq%02d\n' % (M, k) for k in range(G.get('q') or G['K'])))
        if '~Y' in s: s = s.replace('~Y', ''.join('import %sq%d\n' % (M, k) for k in range(G.get('Q') or G['K'])))
        return s.replace('~S', ns).replace('~n', n).replace('~C', 'MixTMCensus' + b).replace('~u', u).replace('~i', h['i']).replace('~N', G['N']).replace('~l', h['l']).replace('~U', M.replace('.', '_')).replace('~M', M).replace('~E', E).replace('~e', E[1:])
    for i, s in enumerate(S):
        if i % 2 == 0: o.append(names(s, PL[0] if i == 0 else PL[min((i - 1) // 2, len(PL) - 1)])); continue
        h = PL[i // 2]; p = path_of(h['w']); X = iter(h['X']); s = names(s, h); s = re.sub('~([phrsoydPRI12])', lambda m: vals(i // 2)[m[1]], s) if vals else s; s = re.sub('~x', lambda m: next(X), s).replace('~w', h['w']).replace('~q', path_list(p))
        for K, T, mt, mp in ((KA, 'T', '~T', '~K'), (KF, 'V', '~V', '~Q')):
            if mt in s or mp in s: y = t_text(h[T], K['t'], K['h'], SPLITS[re.search(r'noncomputable def %s : (\S+) ' % ('t' if T == 'T' else 'u'), s)[1]]); s = s.replace(mt, y[0]).replace(mp, y[1])
        for K, B, mk in ((KA, 'B', '~B'), (KF, 'A', '~A')):
            if h.get(B): s = s.replace(mk, blocks_glue(h['f' + B], [(c, [q[0] for q in L], w) for c, L, w in h[B]], body(i // 2, B) if body else lambda r, k: h[B][r][1][k][1], K))
        o.append(s)
    return ''.join(o)
