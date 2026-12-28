"""trees.py: a certificate of a tree of boxes as Lean text, out of its first box and one string of digits (base 16) for the whole tree.

The digits, in the order in which the tree is walked through: 0 to 4 and a cut one of the (five or six) intervals of the box, first the lower half, then the upper; 5, n and n digits: a test for the labels in this mask, then the
rest of the tree there; 9, k, l and k + 16 l digits: the same with a long mask, whose upper digits say how the test is to be done; 6 no label open; 7, n and n digits: a region.  In the text the tree is written in two pieces: T0 goes down to the boxes on which at most `lim` tests are left, and TR has what follows on each of them.  Both
are packed into numbers, the first digit lowest."""

CUT = '01234ab'


def ends(s):
    """for every node of the tree s: where it ends and how many tests it holds, {start: (end, tests)}"""
    o = {}; open_ = []; i = 0; n = len(s)
    # open_: [start, subtrees still to come, tests so far]
    while True:
        d = s[i]; a = i
        if d in CUT: open_.append([a, 2, 0]); i += 1; continue
        if d == '5': k = int(s[i + 1], 16); open_.append([a, 1, 1]); i += 2 + k; continue
        if d == '9': k = int(s[i + 1], 16) + 16 * int(s[i + 2], 16); open_.append([a, 1, 1]); i += 3 + k; continue
        if d == '6' or d == '8': i += 1
        elif d == '7': i += 2 + int(s[i + 1], 16)
        else: raise ValueError('digit ' + d)
        o[a] = i, 0; t = 0
        while open_:
            x = open_[-1]; x[1] -= 1; x[2] += t
            if x[1]: break
            open_.pop(); o[x[0]] = i, x[2]; t = x[2]
        else:
            assert i == n, 'digits left'; return o


def skip(s, i):
    """the place behind the subtree that begins at i"""
    need = 1
    while need:
        d = s[i]; need -= 1
        if d in CUT: need += 2; i += 1
        elif d == '5': need += 1; i += 2 + int(s[i + 1], 16)
        elif d == '9': need += 1; i += 3 + int(s[i + 1], 16) + 16 * int(s[i + 2], 16)
        else: i += 1 if d in '68' else 2 + int(s[i + 1], 16)
    return i


def pieces(s, lim):
    """(T0, [TR ..]) as strings of digits; lim 0: a point in s stands before each part that hangs on T0"""
    if not lim:
        T, R, i = [], [], 0
        while i < len(s):
            if s[i] == '.': z = skip(s, i + 1); T.append('8'); R.append(s[i + 1:z]); i = z
            else: T.append(s[i]); i += 1
        return ''.join(T), R
    e = ends(s); T, R, todo = [], [], [0]
    while todo:
        i = todo.pop(); z, t = e[i]
        if t <= lim: T.append('8'); R.append(s[i:z])
        else: assert s[i] in CUT, 'a test above the cut'; T.append(s[i]); j = e[i + 1][0]; todo += [j, i + 1]
    return ''.join(T), R


def half(R, d):
    """the two halves of a box, cut at the digit d"""
    a = 2 * CUT.index(d); m = (R[a] + R[a + 1]) // 2; return R[:a + 1] + [m] + R[a + 2:], R[:a] + [m] + R[a + 1:]


def boxes(T, R):
    """the boxes on which the ends of the tree T0 stand, in walking order"""
    o, todo = [], [R]
    for d in T:
        B = todo.pop()
        if d == '8': o.append(B)
        else: x, y = half(B, d); todo += [y, x]
    return o


def table(bs):
    """boxes in one number, 44 bits for each of their numbers, 2^43 added, the first lowest"""
    return '0x%x' % int(''.join('%011x' % (v + (1 << 43)) for b in reversed(bs) for v in reversed(b)), 16)


def number(s): return '0x' + (s[::-1].lstrip('0') or '0')


def literal(v): return '(%d)' % v if v < 0 else '%d' % v


def box(R): return '(Box.mk %s)' % ' '.join(map(literal, R)) if len(R) == 10 else '({ %s } : Box6)' % ', '.join('%s%d := %s' % (c, i // 2, literal(v)) for i, (c, v) in enumerate(zip('ab' * 6, R)))


def head(name, k, g, lines):
    """the first comment, with as many lines as the one that stood there when the file was compiled"""
    return '''/- %s: a certificate for a tree of boxes.  R is the first box, T0 the tree of its cuts down to %d boxes, and TR has
   for each of these the small tree of cases that is left there; Lean's kernel runs all their tests, in %d steps.
%s   The theorem on R stands in the module that joins the certificates. -/
''' % (name, k, g, '   Trees are packed into numbers, one digit (base 16) after the other, the first lowest.\n' * (lines - 3))


def text(name, form, R, s, lim, c, lines=3):
    """form: the lines that are the same in many files, with \\x01 and a letter at the places that are filled in; c: how many boxes one step of the kernel takes"""
    T, L = pieces(s, lim); k = len(L)
    if '\x01C' in form: g = k; b = form.replace('\x01C', ''.join('kcheck ch%d : okAt %d\n' % (j, j) for j in range(k))).replace('\x01k', str(k)).replace('\x01B', table(boxes(T, R)))
    elif '\x01K' in form: g = (k + c - 1) // c; st = '\n'.join('kcheck ch%d : okRange %d %d' % (j, j * c, min(c, k - j * c)) for j in range(g)); b = form.replace('\x01K', st)
    else: g = k; i = form.index('\x01J'); z = form.index('\x01E'); l = form[i + 2:z]; b = form[:i] + '\n'.join(l.replace('\x01j', str(j)) for j in range(k)) + form[z + 2:]
    return head(name, k, g, lines) + b.replace('\x01N', name).replace('\x01R', box(R)).replace('\x01T', number(T)).replace('\x01L', ',\n  '.join('nat_lit ' + number(x) for x in L))
