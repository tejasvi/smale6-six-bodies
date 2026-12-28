"""certificates.py: the certificate files T_0, T_1, .. of one tree T, out of the tree's root box and the codes of its pieces.
A box has five intervals with whole numbers as ends (units of 2^-40). A piece is a box with a small tree of cases, written as digits of base 16, the first digit last in the number:
0 .. 4 cut the interval with this number in two halves (first the lower half, then the upper one); 5 n and n digits: the cases of this mask are out (the rest goes on); 6 done;
7 n and n digits: done by region; 8 left over: this box, with the mask of the cases that are still open, becomes a piece of its own.
The pieces are numbered in the order in which they are left over (piece 0 = the root box), so every box and every mask follows from the root and the codes."""


def lit(x):
    return '(%d)' % x if x < 0 else '%d' % x


def box_text(b):
    return '(Box.mk %s)' % ' '.join([lit(x) for x in b])


def walk(code, box, mask):
    """the left-over boxes of a piece with their masks, in order, and the number of its leaves; code = the digits, the first one first"""
    out, leaves, at, n = [], 0, 0, len(code)
    stack = [(box, mask)]
    while stack:
        b, a = stack.pop()
        while True:
            d = int(code[at], 16) if at < n else 0; at += 1
            if d < 5:
                i = 2 * d; m = (b[i] + b[i + 1]) // 2
                stack.append((b[:i] + (m,) + b[i + 1:], a)); b = b[:i + 1] + (m,) + b[i + 2:]
            elif d == 5:
                k = int(code[at], 16); a &= ~int(code[at + 1:at + 1 + k][::-1], 16); at += 1 + k
            elif d == 7:
                at += 1 + (int(code[at], 16) if at < n else 0); leaves += 1; break
            else:
                leaves += 1
                if d == 8: out.append((b, a))
                elif d != 6: raise ValueError('digit %d in a code' % d)
                break
    return out, leaves


def pieces(root, codes, mask=255):
    """all pieces of the tree: (box, mask, code, left-over boxes, leaves)"""
    queue, k = [(tuple(root), mask)], 0
    while k < len(queue):
        b, a = queue[k]; kids, leaves = walk(codes[k], b, a); queue += kids
        yield b, a, codes[k], kids, leaves
        k += 1
    if k != len(codes): raise ValueError('%d codes for %d pieces' % (len(codes), k))


def piece_text(k, test, p):
    b, a, code, kids, _ = p
    return ('noncomputable def box_c%d : Box := %s\nnoncomputable def tree_c%d : NSTree := unpackT 0x%s\ntheorem cert_c%d : %s box_c%d %d tree_c%d = (true, [%s]) := by decide +kernel\n\n'
            % (k, box_text(b), k, code[::-1], k, test, k, a, k, ', '.join(['(%s, %d)' % (box_text(x), y) for x, y in kids])))


def file_text(name, i, first, group, test, form, head):
    """file number i of the tree, whose pieces are group, numbered from first on; form: the fixed lines before the pieces, @ = name of the tree; head: a function for the comment at the beginning"""
    return head(name, i, first, group) + form.replace('@', name) + ''.join([piece_text(first + j, test, p) for j, p in enumerate(group)]) + 'end Smale6AllMasses.CaseIpB2.NSO2.Cert.%s\n' % name


def head(name, i, first, group):
    return ('/- certificates of the tree %s, file %d: the boxes c%d to c%d with %d leaves,\n   each with its tree of cases and the smaller boxes that are left over. -/\n'
            % (name, i, first, first + len(group) - 1, sum([p[4] for p in group])))
