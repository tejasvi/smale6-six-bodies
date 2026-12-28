"""certificates.py: the certificate files T_0, T_1, .. of one series T, out of its first boxes and the codes of its pieces.
A box has five or six intervals with whole numbers as ends. A piece is a box with a small tree of cases, written as digits of base 16 and a few letters:
0 .. 4 cut the interval with this number in two halves (first the lower half, then the upper one); s the same for the sixth interval; 5 n and n digits: the cases of this mask are out (the rest goes on); 9 n m the same with
n + 16 m digits; 6 done; 7 n and n digits: done by region; r n m the same with n + 16 m digits; x left over: this box, with the mask of the cases that are still open, becomes a piece of its own; y left over and done elsewhere,
no piece of this series. The pieces are numbered in the order in which they are left over; a series can have several first boxes, each with the number of its piece. So every box and every mask follows from the first boxes and
the codes."""
import bisect
import itertools


def lit(x):
    return '(%d)' % x if x < 0 else '%d' % x


def number(code, at, n):
    return int(code[at:at + n][::-1], 16) if n else 0


def walk(code, box, mask):
    """the left-over boxes of a piece, in order: (box, mask, True if it is a piece of this series); and the number of its leaves"""
    out, leaves, at = [], 0, 0
    stack = [(box, mask)]
    while stack:
        b, a = stack.pop()
        while True:
            d = code[at]; at += 1
            if d < '5' or d == 's':
                i = 10 if d == 's' else 2 * int(d); m = (b[i] + b[i + 1]) // 2
                stack.append((b[:i] + (m,) + b[i + 1:], a)); b = b[:i + 1] + (m,) + b[i + 2:]
            elif d == '5' or d == '9':
                k = int(code[at], 16); at += 1
                if d == '9': k += 16 * int(code[at], 16); at += 1
                a &= ~number(code, at, k); at += k
            else:
                leaves += 1
                if d == '7': at += 1 + int(code[at], 16)
                elif d == 'r': at += 2 + int(code[at], 16) + 16 * int(code[at + 1], 16)
                elif d != '6': out.append((b, a, d == 'x'))
                break
    return out, leaves


def pieces(first, codes):
    """all pieces of the series: (box, mask, code, left-over boxes, leaves); first: number of a piece -> its box and mask, for the boxes with which the series begins; the code '' = a piece that no file of the series holds"""
    queue, q = [], 0
    for k, code in enumerate(codes):
        if k in first: b, a = first[k]
        else: b, a = queue[q]; queue[q] = None; q += 1
        if code: kids, leaves = walk(code, b, a); queue += [(x, y) for x, y, z in kids if z]; yield b, a, code, kids, leaves
        else: yield b, a, '', [], 0
    if q != len(queue): raise ValueError('%d boxes are left over' % (len(queue) - q))


def some_pieces(first, codes, wanted):
    """the pieces with these numbers alone: each is found on the way from its first box"""
    before = list(itertools.accumulate([c.count('x') for c in codes], initial=0)); roots = sorted(first); known = {k: tuple(first[k]) for k in roots}
    for k in wanted:
        way = []
        while k not in known: way.append(k); k = bisect.bisect_right(before, k - bisect.bisect_right(roots, k)) - 1      # the piece that left it over
        for c in reversed(way):
            left = [x for x in walk(codes[k], *known[k])[0] if x[2]]; known[c] = left[c - bisect.bisect_right(roots, c) - before[k]][:2]; k = c
    return [(*known[k], codes[k], *walk(codes[k], *known[k])) for k in wanted]


def written(code):
    """the tree of cases as a term"""
    out, at, todo = [], 0, ['t']
    while todo:
        x = todo.pop()
        if x != 't': out.append(x); continue
        d = code[at]; at += 1
        if d < '5' or d == 's': out.append('(.split %s ' % ('5' if d == 's' else d)); todo += [')', 't', ' ', 't']
        elif d == '5' or d == '9':
            k = int(code[at], 16); at += 1
            if d == '9': k += 16 * int(code[at], 16); at += 1
            out.append('(.kill %d ' % number(code, at, k)); at += k; todo += [')', 't']
        elif d == '7': k = int(code[at], 16); out.append('(.region %d)' % number(code, at + 1, k)); at += 1 + k
        elif d == 'r': k = int(code[at], 16) + 16 * int(code[at + 1], 16); out.append('(.region %d)' % number(code, at + 2, k)); at += 2 + k
        else: out.append('.done' if d == '6' else '.ext')
    return ''.join(out)


def piece_text(k, form, p):
    """form: the piece as it stands in the file, with marks: 1 number of the piece, 2 its box, 3 its tree, 4 its mask, 5 the left-over boxes; form['tree']: the tree is one number behind this word"""
    b, a, code, kids, _ = p; box = ' '.join([lit(x) for x in b]); tree = form['tree'] + ' 0x' + (code.replace('x', '8').replace('y', '8').rstrip('0') or '0')[::-1] if form['tree'] else written(code)
    return form['piece'].replace('\x01', str(k)).replace('\x02', box).replace('\x03', tree).replace('\x04', str(a)).replace('\x05', ', '.join(['((%s %s), %d)' % (form['mk'], ' '.join([lit(x) for x in b_]), y) for b_, y, _ in kids]))


def file_text(name, i, numbers, group, form):
    """file number i of the series, whose pieces are group, with these numbers. Marks in the lines before and behind the pieces: @ the series, 6 the number of the file, 7 and 8 its first and last piece, 14 the number of leaves"""
    leaves = sum([p[4] for p in group])
    before = form['before'].replace('\x06', str(i)).replace('\x07', str(numbers[0])).replace('\x08', str(numbers[-1])).replace('\x0e', str(leaves)).replace('@', name)
    return before + ''.join([piece_text(k, form, p) for k, p in zip(numbers, group)]) + form['after'].replace('@', name)
