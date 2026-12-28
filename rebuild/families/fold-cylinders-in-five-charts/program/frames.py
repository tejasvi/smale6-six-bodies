"""frames.py: the texts of a fold cylinder out of short recipes.

A recipe is a list of parts:
    "text"                        these characters (the sign \\1 stands for the full name of the cylinder)
    [k, first, count]             pattern k once for each of the pieces first, first + 1, ..., count of them, in the order of the walk
    ["n", text, first, count]     the text once for each number first, first + 1, ... (\\4 stands for the number with three digits, \\7 for the number)
    ["t", tree, cut, leaf]        a whole tree as one expression; cut and leaf are the forms of a cut and of a leaf
In a pattern \\2 stands for the name of the piece, \\7 for its number in the walk, \\3 for the record of its numbers; and where the numbers stand in three
definitions, \\x0e for the polynomials, \\x0f for the inverse, \\x10 for the record with the names of these two. In the form of a cut \\5 stands for the axis,
\\6 for the place of the cut, \\x12 for the eight ends of the box, \\x13 for the same as fields of a record; in the form of a leaf \\2 stands for the name."""
AXIS = {'X': 'X', 'S': 'S', 'R': 'Re', 'I': 'Im'}
FIELDS = ('xl', 'xh', 'sl', 'sh', 'rl', 'rh', 'il', 'ih')


def pair(re, im):
    return '{ re := %d, im := %d }' % (re, im)


def vector(items):
    return '{ ' + ', '.join('v%d := %s' % (i, t) for i, t in enumerate(items)) + ' }'


def polynomials(v):
    return vector(['{ ' + ', '.join(['c%d := %s' % (i, pair(p[2 * i], p[2 * i + 1])) for i in range(15)] + ['e := %d' % p[30]]) + ' }'
                   for p in (v[10 + 31 * i:41 + 31 * i] for i in range(6))])


def inverse(v):
    return vector([vector([pair(v[196 + 12 * i + 2 * j], v[197 + 12 * i + 2 * j]) for j in range(6)]) for i in range(6)])


def record(chart, v, P, Y):
    """the numbers of a certificate as a record: v = (dr, dc, four times centre and half width, six polynomials of 31 numbers, 72 numbers of the inverse,
    rc, rt, six scales, kind); P and Y: what stands for the polynomials and the inverse"""
    return ('{ ch := DiagChart.%s, dr := %d, dc := %d,\n  xMid := %d, xHw := %d, sMid := %d, sHw := %d,\n  qReMid := %d, qReHw := %d, qImMid := %d, qImHw := %d,\n'
            '  zPred := %s,\n  Y6 := %s,\n  rc := %d, rt := %d, sc := %s,\n  killKind := %d, needNZ := %s }') % (
                chart, *v[:10], P, Y, v[268], v[269], vector([str(t) for t in v[270:276]]), v[276], 'true' if v[276] == 2 else 'false')


def signed(n):
    return str(n) if n >= 0 else '(%d)' % n


def tree(nodes, at, cut, leaf, names):
    """the expression of the tree whose first node is number at: nodes[k] = (axis, place, box) for a cut, (None, number of the piece, box) for a leaf, in the order of the walk"""
    out, still_open, k = [], [], at
    list_, fields = '\x12' in cut, '\x13' in cut
    while True:
        a, m, box = nodes[k]
        k += 1
        if a is None:
            out.append(leaf.replace('\2', names[m]))
            while still_open and still_open[-1]:
                still_open.pop()
                out.append(')')
            if not still_open:
                return ''.join(out)
            still_open[-1] = True
            out.append(' ')
            continue
        t = cut.replace('\5', AXIS[a]).replace('\6', str(m))
        if list_:
            t = t.replace('\x12', ', '.join(map(signed, box)))
        if fields:
            t = t.replace('\x13', ', '.join('%s := %d' % f for f in zip(FIELDS, box)))
        out.append('(' + t + ' ')
        still_open.append(False)


def text(recipe, patterns, name, names, numbers, trees, chart):
    """the text of a recipe; numbers(i) gives the numbers of piece i, trees(tree, cut, leaf) the expression of a tree"""
    out = []
    for p in recipe:
        if isinstance(p, str):
            out.append(p.replace('\1', name))
        elif p[0] == 'n':
            out += [p[1].replace('\1', name).replace('\4', '%03d' % i).replace('\7', str(i)) for i in range(p[2], p[2] + p[3])]
        elif p[0] == 't':
            out.append(trees(p[1], p[2], p[3]))
        else:
            q = patterns[p[0]].replace('\1', name)
            for i in range(p[1], p[1] + p[2]):
                t = q.replace('\2', names[i]).replace('\7', str(i))
                if '\3' in t:
                    v = numbers(i)
                    t = t.replace('\3', record(chart, v, polynomials(v), inverse(v)))
                elif '\x0e' in t:
                    v = numbers(i)
                    t = t.replace('\x0e', polynomials(v)).replace('\x0f', inverse(v)).replace('\x10', record(chart, v, names[i] + '_zp', names[i] + '_y6'))
                out.append(t)
    return ''.join(out)
