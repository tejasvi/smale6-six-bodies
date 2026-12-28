"""certificates.py: the certificate files T_0, T_1, .. of one tree T, out of the tree's root box and the codes of its pieces.
A box has five intervals with whole numbers as ends. A piece is a box with a small tree of cases, written as digits of base 16 and a few letters:
0 .. 4 cut the interval with this number in two halves (first the lower half, then the upper one); 5 n and n digits: the cases of this mask are out (the rest goes on); 9 n m the same with n + 16 m digits; 6 done;
7 n and n digits: done by region; r n m the same with n + 16 m digits; x left over: this box, with the mask of the cases that are still open, becomes a piece of its own; y left over and done elsewhere, no piece of this tree.
(In the Lean text x and y are the digit 8.) The pieces are numbered in the order in which they are left over (piece 0 = the root box), so every box and every mask follows from the root and the codes."""


def lit(x):
    return '(%d)' % x if x < 0 else '%d' % x


def number(code, at, n):
    return int(code[at:at + n][::-1], 16) if n else 0


def walk(code, box, mask):
    """the left-over boxes of a piece, in order: (box, mask, True if it is a piece of this tree); and the number of its leaves"""
    out, leaves, at = [], 0, 0
    stack = [(box, mask)]
    while stack:
        b, a = stack.pop()
        while True:
            d = code[at]; at += 1
            if d < '5':
                i = 2 * int(d); m = (b[i] + b[i + 1]) // 2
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


def pieces(root, codes, mask):
    """all pieces of the tree: (box, mask, code, left-over boxes, leaves); the code '' = a piece that no file of the tree holds"""
    queue, k = [(tuple(root), mask)], 0
    while k < len(queue):
        b, a = queue[k]; queue[k] = None
        if codes[k]: kids, leaves = walk(codes[k], b, a); queue += [(x, y) for x, y, z in kids if z]; yield b, a, codes[k], kids, leaves
        else: yield b, a, '', [], 0
        k += 1
    if k != len(codes): raise ValueError('%d codes for %d pieces' % (len(codes), k))


def written(code):
    """the tree of cases as a term"""
    out, at, todo = [], 0, ['t']
    while todo:
        x = todo.pop()
        if x != 't': out.append(x); continue
        d = code[at]; at += 1
        if d < '5': out.append('(.split %s ' % d); todo += [')', 't', ' ', 't']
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


def file_text(name, i, numbers, group, form, head):
    """file number i of the tree, whose pieces are group, with these numbers; head: a function for the comment at the beginning"""
    return head(name, i, numbers, group) + form['before'].replace('@', name) + ''.join([piece_text(k, form, p) for k, p in zip(numbers, group)]) + form['after'].replace('@', name)


def head(name, i, numbers, group):
    return ('/- certificates of the tree %s, file %d: the boxes c%d to c%d with %d leaves,\n   each with its tree of cases and the smaller boxes that are left over. -/\n'
            % (name, i, numbers[0], numbers[-1], sum([p[4] for p in group])))
