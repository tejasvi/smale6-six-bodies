"""numbered.py: the joining files whose cells have numbers, out of a tree of numbers.
A box was cut into cells; cell 0 is the box itself, every cell has a certificate, which leaves over some smaller cells (its children) or none. The cells are numbered as they come up: the children of cell 0 first, then those of cell 1, and so on.
So the number of children of every cell gives the whole tree. The certificates stand 60 or 64 in a file, in the order of the numbers; a joining file imports the certificate files of its cells.
Two ways to divide a tree into joining files: all cells in one file; or by first cells (roots): a file holds all that hangs below its first cells. Inside a file the cells stand either with the highest number first (order d) or each one after its
children (order p)."""


class Tree:
    def __init__(self, counts, size):
        """counts[c] = number of children of cell c; size = certificates in a file"""
        self.counts = counts; self.size = size; self.first = f = [0] * len(counts); n = 1
        for c, k in enumerate(counts): f[c] = n; n += k

    def below(self, roots):
        """the cells below the first cells, each after its children"""
        out = []; todo = [(c, 0) for c in reversed(roots)]
        while todo:
            c, done = todo.pop(); k = self.counts[c]
            if done or not k: out.append(c)
            else: todo.append((c, 1)); todo += [(x, 0) for x in range(self.first[c] + k - 1, self.first[c] - 1, -1)]
        return out


def text(form, tree, t, roots, order):
    """form: the parts that are the same in all files of a kind, the name of the tree as \\1, the number of a cell as \\0; roots: the first cells of the file, or None for all cells"""
    g = lambda k: form[k].replace('\1', tree); cells = range(len(t.counts) - 1, -1, -1) if roots is None else t.below(roots); cells = sorted(cells, reverse=True) if order == 'd' else cells
    leaf = g('leaf').split('\0'); a, z, b = g('node').split('\0'), g('close').split('\0'), form['child']; own = sorted({c // t.size for c in cells})
    out = [form['head'], 'import %s\n' % form['first'], ''.join(['import %s_%d\n' % (tree, i) for i in own]), '\n', g('pre')]
    for c in cells:
        s = str(c); n = t.counts[c]; f = t.first[c]
        out.append('\n\n' + (s.join(a) + 'rcases hx with ' + ' | '.join(['rfl'] * n) + '\n' + ''.join(['%s%d%s\n' % (b[0], k, b[1]) for k in range(f, f + n)]) + s.join(z) if n else s.join(leaf)))
    return ''.join(out) + g('last' if 0 in cells else 'end')
