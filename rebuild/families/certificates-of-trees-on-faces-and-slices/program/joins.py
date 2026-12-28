"""joins.py: the files that join a tree of certificates. They hold one theorem ok_c<k> for each piece k of the tree: every label open on its box is settled there. It follows from the certificate of the piece and from the theorems of the
boxes that the certificate leaves over.
The theorems are spread over series of files: the pieces of a series stand in falling order (or branch for branch, what comes out of a piece before it), so many in each file. Which pieces belong to a series is given by a range of numbers, or by marks: a mark (k, s) says that piece k and all
that comes out of it belong to series s, as far as no other mark stands below."""


def left_over(code):
    """the left-over boxes of a piece in their order: x = a piece of this tree, y = settled by other words"""
    o, at = [], 0
    while at < len(code):
        d = code[at]
        if d in 'xy': o.append(d)
        at += 2 + int(code[at + 1], 16) if d in '57' else 3 + int(code[at + 1], 16) + 16 * int(code[at + 2], 16) if d in '9r' else 1
    return ''.join(o)


def children(codes, first=(0,)):
    """for each piece the numbers of the pieces that come out of it (None where the box is settled by other words); first: the pieces that come out of no other"""
    first = set(first); r = []; n = 0
    while n in first: n += 1
    for c in codes:
        w = []
        for d in left_over(c) if 'x' in c or 'y' in c else '':
            if d == 'x':
                w.append(n); n += 1
                while n in first: n += 1
            else: w.append(None)
        r.append(w)
    return r


def members(series, marks, kids):
    """the pieces of each series, in falling order, or branch for branch (order = post)"""
    M = [list(range(s['to'] - 1, s['from'] - 1, -1)) if 'to' in s else [] for s in series]
    if marks:
        at = dict(marks); own = [0] * len(kids)
        for k, w in enumerate(kids):                                   # a piece comes before all that come out of it
            if k in at: own[k] = at[k]
            if own[k] >= 0: M[own[k]].append(k)
            for c in w:
                if c is not None: own[c] = own[k]
        for i, (s, m) in enumerate(zip(series, M)):
            if s.get('order') == 'post':                                 # what comes out of a piece stands before it, branch for branch
                w = []; todo = [(k, 0) for k, x in reversed(marks) if x == i]
                while todo:
                    k, done = todo.pop()
                    if done: w.append(k); continue
                    todo.append((k, 1)); todo += [(c, 0) for c in reversed(kids[k]) if c is not None and own[c] == i]
                M[i] = w
            elif 'to' not in s: m.reverse()
    return M


def name(tree, s, i):
    """the name of file i of a series"""
    return tree + s['kind'] + ('' if s['style'] == 0 else '%d' % s['group'] if s['style'] == 1 else '_%d' % i if s['style'] == 2 else '_%d' % s['group'] if s['style'] == 4 else '_g%d_%d' % (s['group'], i))


def numbers(s, M, i):
    """the pieces of file i of a series with the members M"""
    return M[i * s['size']:(i + 1) * s['size']]


def theorem(k, mask, kids, F, args):
    """F: the wordings without and with left-over boxes; marks: 1 the number, 2 the open labels, 3 the lines for the left-over boxes"""
    if not kids: return F[0].replace('\x01', str(k)).replace('\x02', str(mask))
    return F[1].replace('\x03', '    rcases hx with ' + ' | '.join(['rfl'] * len(kids)) + '\n' + ''.join(['    · exact %s\n' % (c if isinstance(c, str) else ('ok_c%d %s' % (c, args)).rstrip()) for c in kids])).replace('\x01', str(k)).replace('\x02', str(mask))


def text(tree, s, i, M, kids, masks, filed, p, head):
    """file i of the series s with the members M. p: imports before the others (pre), fixed lines (mid), wordings (F), args, last lines (tail), glue = the joining files that are imported ('before': the one before this in its series),
    certs = numbers of the imported certificate files where they are not just the ones that hold the pieces of this file, order: which of the two come first; mark 4 = the name of the tree"""
    K = numbers(s, M, i); at = lambda x: x.replace('\x04', tree); G = [name('', s, i - 1)] if p['glue'] == 'before' else p['glue']
    certs = ['_%d' % x for x in (sorted({filed[k] for k in K if k in filed}) if p['certs'] is None else [x for a, b in p['certs'] for x in range(a, b + 1)])]; I = certs + G if p['order'] == 'cg' else G + certs; F = [at(x) for x in p['F']]
    return at(head) + ''.join(['import %s\n' % at(x) for x in p['pre']] + ['import %s%s\n' % (tree, x) for x in I]) + at(p['mid']) + '\n\n'.join([theorem(k, masks[k], kids[k], F, p['args']) for k in K]) + at(p['tail'])


def own_text(r, head):
    """a file that does not follow the rule: imports, fixed lines, wordings, words behind the names ok_c<k>, theorems (number, open labels, wording, for each left-over box number and words, or other words), last lines"""
    I, mid, F, A, T, tail = r
    return head + ''.join(['import %s\n' % x for x in I]) + mid + '\n\n'.join([theorem(k, m, [c if a is None else ('ok_c%d %s' % (c, A[a])).rstrip() for c, a in C], [F[f], F[f]], '') for k, m, f, C in T]) + tail


def head(tree, rest, lines, K):
    """the comment at the beginning, with as many lines as the one that stood there"""
    w = 'tree %s, joining file %s: %d theorems for the pieces c%d to c%d: what is left open on each box is settled by its certificate and by the boxes that come out of it' % (tree, rest, len(K), K[-1], K[0])
    return '/- %s -/\n' % w if lines == 1 else '/- %s\n%s-/\n' % (w, '\n' * (lines - 2))
