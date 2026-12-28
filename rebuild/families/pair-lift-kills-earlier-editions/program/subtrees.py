"""Takes whole subtrees out of one long proof into modules of their own.

cut(folder, wave, job, most, form, order=None, want=None): folder/mods.lst names the one text below folder; its lemmas g<n>, q<n>, t<n> form a tree with the root g0. A subtree of at most `most` leaves goes out with
all lemmas that it uses, word for word. form 2: only subtrees that use no fitted record, as parts P.. numbered on behind the writer's own; form 3: the others too, as parts S.. . The parts are filled in the order of
the weights (leaves and a little for every lemma), each into the first part that has room.
Subtrees of the same weight: the tool of that day took them in the order in which Python handed out a set, another one in every run. So `order` names the subtrees part by part ([[name, ..], ..], 308 for g308); without it they come
in the order of the text. The comment of a part gives its weight without the decimals; for a weight like 149.5 the last bit of the sum decides, and where our sum gives the other number, the order names it (=149 behind
the subtrees). want = {part: SHA-256}: finds the order by the known sums. Returns the order when it is not the one of the text, else None."""
import os, re, sys, hashlib, itertools, math
sys.setrecursionlimit(100000)
HEAD = '\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'


def cut(D, W, J, T, form, order=None, want=None, limit=400000):
    mods = [l.strip() for l in open(D + '/mods.lst') if l.strip()]
    if len(mods) != 1: return None
    f = D + '/' + mods[0].replace('.', '/') + '.lean'; t = open(f).read(); d = os.path.dirname(f); b = re.split(r'(?m)^(?=theorem |noncomputable def |def |/-- |/-! |end |#print|namespace |open |set_option |import )', t); nm = {}
    for i, x in enumerate(b):
        m = re.match(r'(?:theorem|noncomputable def|def) ([gqt]\d+\w*)\b', x)
        if m: nm[m.group(1)] = i
    holds = {}      # lemma of one of the writer's own parts -> that part
    if form == 3:
        for x in sorted(os.listdir(d)):
            if re.match(re.escape(J) + r'P(\d+)\.lean$', x):
                for y in re.findall(r'(?m)^(?:theorem|noncomputable def|def) ([gqt]\d+\w*)\b', open(d + '/' + x).read()): holds[y] = x[:-5]
    N = re.compile(r'(?<![\w.])([gqt]\d+(?:_\w+)?)\b'); ref, ext, wt, wf, fr = {}, {}, {}, {}, {}
    for n, i in nm.items(): s = set(N.findall(b[i].split(':', 1)[1])) - {n}; ref[n] = sorted((x for x in s if x in nm), key=nm.get); ext[n] = {x for x in s if x not in nm}
    for n in sorted(nm, key=nm.get):      # weights: one for a leaf, 0.3 for a lemma; wt in tenths, wf as that tool added them up
        a, e = b[nm[n]].count('(.d ('), len(ext[n]) if form == 3 else 0; wt[n] = 10 * a + 3 + 3 * e + sum(wt[x] for x in ref[n]); wf[n] = (a + 0.3 + 0.3 * e if form == 3 else a + 0.3) + sum(wf[x] for x in ref[n]); fr[n] = form == 2 and (bool(ext[n]) or any(fr[x] for x in ref[n]))
    if wf.get('g0', 0) < 1.5 * T: return None
    ch, st = [], ['g0']
    while st:
        n = st.pop()
        if not fr[n] and wf[n] <= T:
            if wf[n] >= 6: ch.append(n)
            continue
        st += [x for x in ref[n] if x.startswith('g') and '_' not in x or x.startswith('t')]
    if len(ch) < 2: return None

    def closure(n):
        a, s = set(), [n]
        while s:
            x = s.pop()
            if x not in a: a.add(x); s += ref[x]
        return a
    C = {n: closure(n) for n in ch}; E = {n: {holds[y] for x in C[n] for y in ext[x]} for n in ch} if form == 3 else {n: set() for n in ch}
    ns = re.search(r'(?m)^namespace (\S+)$', t).group(1); op = next(x for x in b if x.startswith('open ')); lib = [x.strip().split('\n')[0] for x in b if x.startswith('import ') and not x.startswith('import NPKH2.')]

    def pack(L):
        P = []
        for n in sorted(L, key=lambda n: (-wf[n], nm[n])):
            k = next((p for p in P if p[0] + wf[n] <= 1.05 * T), None)
            if k is None: P.append([wf[n], [n]])
            else: k[0] += wf[n]; k[1].append(n)
        return P

    def leaves(p):
        w = wf[p[0]]
        for n in p[1:]: w += wf[n]
        return '%.0f' % w

    def text(m, r, p, tail=True):
        I = sorted(nm[x] for n in p for x in C[n]); e = sorted({y for n in p for y in E[n]})
        say = "%s subtrees (%s leaves) of the lift %s (text of npgLeafH2's writer v45, cut by tauPM1's q_split_v2)" % (len(p), r, ns) if form == 2 else "%s subtrees (%s leaves) of the lift %s, over %d parts with fresh records (text of the writer, cut by tauPM1's q_split_v3)" % (len(p), r, ns, len(e))
        s = '\n'.join(lib + ['import NPKH2.%s.%s' % (W, y) for y in e]) + HEAD + '/-! NPKH2.%s.%s: %s. Standard axioms only. -/\n\nnamespace %s\n\n%s\n\n' % (W, m, say, ns, op.strip()) + ''.join(b[i].rstrip() + '\n' for i in I) + '\nend %s\n\n' % ns
        return s + ends(p) if tail else s
    ends = lambda p: ''.join('#print axioms %s.%s\n' % (ns, n) for n in p)
    if form == 2:
        n0 = max([int(m.group(1)) for x in os.listdir(d) for m in [re.match(re.escape(J) + r'P(\d+)\.lean$', x)] if m] + [0]); packs = [pack(ch)]; first = [('P', n0 + 1)]
    else: A1, A2 = pack([n for n in ch if not E[n]]), pack([n for n in ch if E[n]]); packs = [A2, A1]; first = [('S', 1), ('S', 1 + len(A2))]
    parts = [('%s%s%02d' % (J, z, a + k), q) for (z, a), P in zip(first, packs) for k, q in enumerate(P)]; plain = [list(q[1]) for _, q in parts]; found = None; say = {}
    if order:
        say = {m: x[1:] for (m, _), o in zip(parts, order) for x in o if x[:1] == '='}; parts = [(m, [q[0], ['g' + x if x.isdigit() else x for x in o if x and x[0] != '='] or q[1]]) for (m, q), o in zip(parts, order)]
    elif want:
        i = 0
        for P in packs:
            free = {}      # the subtrees of one weight that no part has yet
            for q in P:
                for n in q[1]: free.setdefault(wt[n], []).append(n)
            todo = list(range(i, i + len(P))); i += len(P)
            for go in range(2):
                for k in list(todo):
                    m, q = parts[k]; w = want.get('NPKH2.%s.%s' % (W, m)); G = [(g, len(list(a))) for g, a in itertools.groupby(q[1], key=wt.get)]
                    if w is None: continue
                    if math.prod(math.comb(len(free[g]), c) * math.factorial(c) for g, c in G) > limit: continue
                    half = sum(g * c for g, c in G) // 10 if sum(g * c for g, c in G) % 10 == 5 else None
                    for sets, r in ((z, r) for z in itertools.product(*[itertools.combinations(free[g], c) for g, c in G]) for r in ([leaves([n for s in z for n in s])] if half is None else ['%d' % half, '%d' % (half + 1)])):
                        h = hashlib.sha256(text(m, r, [n for s in sets for n in s], False).encode()); hit = None
                        for o in itertools.product(*[itertools.permutations(s) for s in sets]):
                            p = [n for s in o for n in s]; x = h.copy(); x.update(ends(p).encode())
                            if x.hexdigest() == w: hit = p; break
                        if hit:
                            if leaves(hit) != r: say[m] = r
                            for n in hit: free[wt[n]].remove(n)
                            parts[k] = (m, [q[0], hit]); todo.remove(k); break
            for k in todo:      # not found: what is left, in the order of the text
                m, q = parts[k]; p = []
                for g, a in itertools.groupby(q[1], key=wt.get):
                    for _ in a: p.append(free[g].pop(0))
                parts[k] = (m, [q[0], p])
        found = [q[1] for _, q in parts]; found = [[n[1:] if n[0] == 'g' else n for n in p] + ['=' + say[m] for _ in '1' if m in say] for (m, _), p in zip(parts, found)] if found != plain or say else None
    gone = {nm[x] for _, q in parts for n in q[1] for x in C[n]}
    for m, q in parts: open('%s/%s.lean' % (d, m), 'w').write(text(m, say.get(m) or leaves(q[1]), q[1]))
    L = [i for i, x in enumerate(b) if x.startswith('import ')][-1]; new = ''.join('import NPKH2.%s.%s\n' % (W, m) for m, _ in parts)
    open(f, 'w').write(''.join(x.split('\n', 1)[0] + '\n' + new + x.split('\n', 1)[1] if i == L else x for i, x in enumerate(b) if i not in gone)); return found
