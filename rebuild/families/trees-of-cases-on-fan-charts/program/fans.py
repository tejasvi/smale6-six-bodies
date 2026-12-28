"""fans.py: the list files of a fan chart, out of the chart's tree of cases.
A box has five intervals with whole numbers as ends. The tree starts from one box and a mask of labels that are still open. Code of a tree, in the order node, first part, second part; the numbers are written in base 16, lowest digit first:
0 .. 4         cut the interval with this number at its middle (rounded down): first the lower part, then the upper one
a .. e  n p    cut the interval 0 .. 4 at the point p, a number of n digits
5  n m         the labels of the mask m (n digits) are excluded on the whole box; the rest goes on
6              nothing is open any more
8              the box lies outside of the domain
x              in the upper tree only: here begins a piece, a small tree of its own that stands as one entry in a list file
The upper tree gives the boxes and the open labels of all pieces and of all nodes with excluded labels above them."""


def number(c, at):
    """n and n digits -> the number, the place behind it"""
    n = int(c[at], 16); return int(c[at + 1:at + 1 + n][::-1] or '0', 16), at + 1 + n


def upper(code, box, mask):
    """the upper tree: ('x', box, open labels) for each piece, ('5', box, excluded labels) for each node with excluded labels, in order"""
    todo, at = [(box, mask)], 0
    while todo:
        b, m = todo.pop(); d = code[at]; at += 1
        if d == 'x': yield 'x', b, m; continue
        if d == '5': v, at = number(code, at); yield '5', b, v; todo.append((b, m & ~v)); continue
        if d > '9': a = 'abcde'.index(d); v, at = number(code, at)
        else: a = int(d); v = (b[2 * a] + b[2 * a + 1]) // 2
        todo += [(b[:2 * a] + (v,) + b[2 * a + 1:], m), (b[:2 * a + 1] + (v,) + b[2 * a + 2:], m)]
    if at != len(code): raise ValueError('the code of the upper tree is too long')


def term(code, box):
    """the small tree of a piece as Lean writes it, the number of its ends, the number of its exclusions (each label counted)"""
    out, todo, at, ends, labels = [], [box], 0, 0, 0                                                    # todo: boxes and words that are still to be written
    while todo:
        b = todo.pop()
        if isinstance(b, str): out.append(b); continue
        d = code[at]; at += 1
        if d in '68': out.append('.done' if d == '6' else '.out'); ends += 1; continue
        if d == '5': v, at = number(code, at); labels += bin(v).count('1'); w = '.kill %d ' % v; parts = [b]
        else:
            if d > '9': a = 'abcde'.index(d); v, at = number(code, at)
            else: a = int(d); v = (b[2 * a] + b[2 * a + 1]) // 2
            w = '.split %d (%d) ' % (a, v); parts = [b[:2 * a + 1] + (v,) + b[2 * a + 2:], b[:2 * a] + (v,) + b[2 * a + 1:]]
        out.append('(' + w); todo.append(')')
        if len(parts) == 2: todo += [parts[1], ' ']
        todo.append(parts[0])
    if at != len(code): raise ValueError('the code of a piece is too long')
    return ''.join(out), ends, labels


def box_text(b):
    return 'Box.mk ' + ' '.join(['(%d)' % x for x in b])


def list_file(name, chart, form, pieces, sizes, first):
    """a list file: its pieces (box, open labels, code), then for each of its ranges of pieces the statement that the kernel checks"""
    T = [(b, m, *term(c, b)) for b, m, c in pieces]; block = form['block']; a = 0
    head = '/- chart %s: the pieces %d to %d of its tree of cases, %d ends; each with its box, the labels still open there and its own small tree. -/\n' % (chart, first, first + len(T) - 1, sum([t[3] for t in T]))
    out = [head, form['before'], ',\n'.join(['  ((%s), (%d, %s))' % (box_text(b), m, t) for b, m, t, _, _ in T]), '\n]\n\n']
    for j, n in enumerate(sizes):
        g = T[a:a + n]; line = '-- entries %d..%d: %d leaves' % (a, a + n - 1, sum([t[3] for t in g])) + (', %d label kills' % sum([t[4] for t in g]) if form['kills'] else '')
        out.append(block.replace('\x03', line).replace('\x04', str(j)).replace('\x05', '%d %d' % (a, n))); a += n
    return ''.join(out + [form['end']]).replace('\x01', name).replace('\x02', chart)


def kill_file(name, chart, form, nodes, first):
    """a kill list: nodes (box, excluded labels) of the tree above its pieces, each with its statement"""
    head = '/- chart %s: the nodes %d to %d with excluded labels above the pieces of its tree of cases, each with its box. -/\n' % (chart, first, first + len(nodes) - 1)
    out = [head, form['before'], ',\n'.join(['  ((%s), %d)' % (box_text(b), v) for b, v in nodes]), '\n]\n\n'] + [form['block'].replace('\x04', str(j)) for j in range(len(nodes))]
    return ''.join(out + [form['end']]).replace('\x01', name).replace('\x02', chart)


S = 'Smale6AllMasses.CaseIpB2.NSO2.Fan.'
OPTIONS = ''.join(['set_option %s\n' % x for x in ('autoImplicit false', 'maxRecDepth 100000', 'maxHeartbeats 0', 'Elab.async false', 'profiler true', 'profiler.threshold 1000')])


def theorems(q, code, box, mask, lists, kills, names):
    """the theorems of the joining files: name -> its text in parts. Each says that one box of the upper tree is covered; its term goes through the tree below this box as far as the boxes of other theorems.
    lists: for each list file the sizes of its ranges, and whether it states the merged check; kills: for each kill list its number of nodes, and the same; names: number of a node of the upper tree -> name of the theorem"""
    chart = q.rpartition('_c')[0]; d, ok, mg = S + 'M6' + chart + '.D6', S + 'M6' + chart + '.dataOK6_ok', S + 'C8.MG' + chart; out = {}

    def pieces():
        for i, (sizes, merged) in enumerate(lists):
            k = '%sC8.K8%s_%d' % (S, q, i); a = 0
            for j, n in enumerate(sizes):
                ref = '(%sC8M.chunkRangeOKM_imp %s %s.M %s.CK %d %d %s.mergeOK_ok %s.ck_%d)' % (S, d, mg, k, a, n, mg, k, j) if merged else '%s.ck_%d' % (k, j)
                for x in range(n): yield ' from chunkRange6_cover %s %s %s.CK %d %d %d %s (by decide))' % (d, ok, k, a, n, x, ref)
                a += n

    def nodes():
        for i, (n, merged) in enumerate(kills):
            k = '%sC8.KM8%s_%d' % (S, q, i)
            for j in range(n): yield ' = true from killAt6_mask %s %s.KM %d %s) ' % (d, k, j, '(%sC8M.killAtM_imp %s %s.M %s.KM %d %s.mergeOK_ok %s.km_%d)' % (S, d, mg, k, j, mg, k, j) if merged else '%s.km_%d' % (k, j))

    P, V, todo, at, number_of_node = pieces(), nodes(), [(box, mask, None)], 0, -1
    while todo:
        b, m, o = todo.pop()
        if m is None: o.append(b); continue                                                             # a word that closes a term
        number_of_node += 1; n = names.get(number_of_node); t = '(' + box_text(b) + ')'
        if n:
            if o is not None: o.append(n)
            o = out[n] = ['theorem %s : CoverOK6 %s %s %d :=\n  ' % (n, d, t, m)]
        c = code[at]; at += 1
        if c == 'x': o += ['(show CoverOK6 %s %s %d' % (d, t, m), next(P)]; continue
        if c == '5': v, at = number(code, at); o += ['(cover6_kill %s %s %s %d %d (show killMask6 %s %s %d' % (d, ok, t, m, v, d, t, v), next(V)]; todo += [(')', None, o), (b, m & ~v, o)]; continue
        if c > '9': a = 'abcde'.index(c); v, at = number(code, at)
        else: a = int(c); v = (b[2 * a] + b[2 * a + 1]) // 2
        o.append('(cover6_split %s %s %d %d (%d)\n    ' % (d, t, m, a, v)); todo += [(')', None, o), (b[:2 * a] + (v,) + b[2 * a + 1:], m, o), ('\n    ', None, o), (b[:2 * a + 1] + (v,) + b[2 * a + 2:], m, o)]
    return out


def marks(line, starts):
    """the places of the theorems: words <distance to the node before><level letter>; the theorems of a level (a, b, ..) are numbered in the order of the tree, beginning with its start; z = cover_root"""
    at, nxt, r = 0, dict(zip('abcdefghijkl', starts)), {}
    for w in line.split(' '):
        at += int(w[:-1])
        if w[-1] == 'z': r[at] = 'cover_root'
        else: r[at] = 'cover_part_%d' % nxt[w[-1]]; nxt[w[-1]] += 1
    return r


def join_file(q, f, T):
    """one joining file. f: number of the part (-1: the file of the whole chart), number of parts, pieces, imports, theorems (ranges of numbers, -1 = cover_root), whether the axioms are printed,
    whether one more empty line stands before the theorems"""
    part, parts, size, imports, ranges, axioms, line = f; chart = q.rpartition('_c')[0]; out = []
    out.append('/- chart %s: %s of its tree of cases covered, out of the pieces below. -/\n' % (chart, 'boxes' if part >= 0 else 'the first box'))
    if parts: out.append('-- part %d of %d, with %d pieces\n' % (part, parts, size) if part >= 0 else '-- the last file, after %d parts\n' % parts)
    for x in imports: out += ['import %s\n' % x] if isinstance(x, str) else ['import NSFan%s8%s_%s%d\n' % ('KM' if x[0] == 'M' else x[0], q, 'P' if x[0] == 'G' else '', i) for i in range(x[1], x[2] + 1)]
    out.append('\n%s\nnamespace %sC8.G8%s\n\nopen %s\nopen Smale6AllMasses.CaseIpB2.NSO2.Tree\n\n' % (OPTIONS, S, q, S[:-1]) + '\n' * line); body = []
    for a, b in ranges: body += [''.join(T['cover_part_%d' % k if k >= 0 else 'cover_root']) for k in range(a, b + 1)]
    out += ['\n\n'.join(body), '\n\nend %sC8.G8%s\n' % (S, q)]
    if axioms: out.append('\n#print axioms %sC8.G8%s.cover_root\n' % (S, q))
    return ''.join(out)
