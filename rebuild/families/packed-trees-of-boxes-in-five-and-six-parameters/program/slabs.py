"""slabs.py: from the first boxes and the codes of a file to its pieces and to the seven packed numbers.
A code is a row of digits of base 16. It describes the tree of cases of one piece, read from the left:
  0 .. 5    this interval is cut at its middle; the case of the lower half follows, then the case of the upper half
  6 n d..   the labels of the mask d.. are done (n digits, the lowest first); the rest of the case follows
  7         end: no label is open any more
  8 n d..   end: the box passes the region test with this number (n digits, the lowest first)
  9         end: the box is left over; it is a piece of its own
A box is a tuple of whole numbers: lower end, upper end of each interval. A mask is a set of labels as the bits of a number."""


def walk(T, at, box, mask):
    """the piece whose code begins at this place: the boxes that it leaves over, in order, each with its open labels; the place behind its code"""
    S = [(box, mask)]; left = []
    while S:
        b, m = S.pop()
        while True:
            d = T[at]; at += 1
            if d < '6': i = 2 * int(d); v = (b[i] + b[i + 1]) // 2; S.append((b[:i] + (v,) + b[i + 1:], m)); b = b[:i + 1] + (v,) + b[i + 2:]
            elif d == '6': n = int(T[at], 16); m &= ~int(T[at + 1:at + 1 + n][::-1] or '0', 16); at += 1 + n
            elif d == '8': at += 1 + int(T[at], 16); break
            else:
                if d == '9': left.append((b, m))
                break
    return left, at


def pieces(first, T):
    """all pieces of a file: one tree after the other, each in the order in which its boxes are left over: (place of the code, box, open labels, numbers of the pieces that it leaves over); the numbers of the first boxes"""
    P = []; roots = []; at = 0
    for box in first:
        base = len(P); roots.append(base); row = [(box, 255)]; j = 0
        while j < len(row): left, end = walk(T, at, *row[j]); k = base + len(row); row += left; P.append((at, *row[j], range(k, k + len(left)))); at = end; j += 1
    if at != len(T): raise ValueError('codes left over')
    return P, roots


def number(L, width):
    """whole numbers in fields of this many digits, the first one lowest, as the digits of one number"""
    return ''.join(['%0*x' % (width, x) for x in reversed(L)]).lstrip('0') or '0'


def packed(P, roots, T):
    """tslab: the codes; bslab: the boxes, 12 digits an end, an end v as 2 v or, below 0, as -2 v - 1; oslab: the places of the codes; aslab: the open labels; kslab: for each piece the number of its children, then their numbers;
    koslab: the places there; rkslab: the numbers of the first boxes"""
    K, at = [], []
    for p in P: at.append(len(K)); K.append(len(p[3])); K += p[3]
    return dict(tslab=T[::-1].lstrip('0') or '0', bslab=number([2 * v if v >= 0 else -2 * v - 1 for p in P for v in p[1]], 12), oslab=number([p[0] for p in P], 8), aslab=number([p[2] for p in P], 2), kslab=number(K, 8), koslab=number(at, 8), rkslab=number(roots, 8))


def head(chart, start, roots, n):
    return '/- First boxes %d .. %d of the chart %s: the %d pieces of their trees of boxes, packed into whole numbers.\n   For each piece Lean\'s kernel computes that all tests of its tree of cases pass. -/\n' % (start, start + roots - 1, chart, n)


def file_text(chart, n, start, first, T, form, top=head):
    """the text of the file n of a chart; start: number of its first box in the chart"""
    P, roots = pieces(first, T); W = packed(P, roots, T); W.update(chart=chart, n=str(n), start=str(start), pieces=str(len(P)), roots=str(len(roots)))
    W['checks'] = ''.join(['kcheck ch_%d : okRangeG okAt %d 1\n' % (k, k) for k in range(len(P))] + ['kcheck rt_%d : okRangeG okRt %d 8\n' % (k, 8 * k) for k in range(-(-len(roots) // 8))])
    return top(chart, start, len(roots), len(P)) + ''.join([W[x] if i % 2 else x for i, x in enumerate(form)])
