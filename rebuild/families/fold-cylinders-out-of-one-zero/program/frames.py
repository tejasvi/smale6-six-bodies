# The texts of a fold cylinder out of short recipes.
#
# A recipe is a list of parts:
#   "text"                        these characters (the sign \1 stands for the name of the cylinder)
#   [k, first, count]             pattern k once for each of the leaves first, first + 1, ..., count of them in the order of the walk (one step at a time)
#   ["n", text, first, count]     the text once for each number first, first + 1, ... (\4 stands for the number with three digits)
#   ["t", tree, cut, leaf]        a whole tree as one expression; cut and leaf are the forms of a cut and of a leaf
# In a pattern \2 stands for the name of the leaf and \3 for the record of its numbers; in the form of a cut \5 stands for the axis and \6 for the place of the cut.
AXIS = {'X': 'X', 'S': 'S', 'R': 'Re', 'I': 'Im'}


def pair(re, im): return '{ re := %d, im := %d }' % (re, im)


def record(chart, dr, dc, v, needs):
    """the numbers of a certificate as a record: v = (dr, dc, four mids and half widths, six polynomials of 31 numbers, 72 numbers of the inverse, rc, rt, six scales, kind)"""
    vec = lambda items: '{ ' + ', '.join('v%d := %s' % (i, t) for i, t in enumerate(items)) + ' }'
    poly = lambda p: '{ ' + ', '.join(['c%d := %s' % (i, pair(p[2 * i], p[2 * i + 1])) for i in range(15)] + ['e := %d' % p[30]]) + ' }'
    P = vec([poly(v[10 + 31 * i:41 + 31 * i]) for i in range(6)]); Y = vec([vec([pair(v[196 + 12 * i + 2 * j], v[197 + 12 * i + 2 * j]) for j in range(6)]) for i in range(6)])
    n = v[2:10]
    return ('{ ch := DiagChart.%s, dr := %d, dc := %d,\n  xMid := %d, xHw := %d, sMid := %d, sHw := %d,\n  qReMid := %d, qReHw := %d, qImMid := %d, qImHw := %d,\n'
            '  zPred := %s,\n  Y6 := %s,\n  rc := %s, rt := %s, sc := %s,\n  killKind := %d, needNZ := %s }') % (chart, dr, dc, *n, P, Y, v[268], v[269], vec([str(t) for t in v[270:276]]), v[276], needs)


def tree(nodes, at, cut, leaf, names):
    """the expression of the tree whose first node is number at: nodes[k] = (axis, place) for a cut, (None, number of the leaf) for a leaf, in the order of the walk"""
    out = []; open_ = []; k = at
    while True:
        a, m = nodes[k]; k += 1
        if a is None:
            out.append('(' + leaf.replace('\2', names[m]) + ')')
            while open_ and open_[-1] == 1: open_.pop(); out.append(')')
            if not open_: return ''.join(out), k
            open_[-1] = 1; out.append(' ')
        else: out.append('(' + cut.replace('\5', AXIS[a]).replace('\6', str(m)) + ' '); open_.append(0)


def text(recipe, patterns, name, names, rec, trees):
    """the text of a recipe; rec(i) gives the record of leaf i, trees(tree, cut, leaf) the expression of a tree"""
    out = []
    for p in recipe:
        if isinstance(p, str): out.append(p.replace('\1', name))
        elif p[0] == 'n': out += [p[1].replace('\1', name).replace('\4', '%03d' % i) for i in range(p[2], p[2] + p[3])]
        elif p[0] == 't': out.append(trees(p[1], p[2], p[3]))
        else:
            q = patterns[p[0]].replace('\1', name)
            for i in range(p[1], p[1] + p[2]): t = q.replace('\2', names[i]); out.append(t.replace('\3', rec(i)) if '\3' in t else t)
    return ''.join(out)
