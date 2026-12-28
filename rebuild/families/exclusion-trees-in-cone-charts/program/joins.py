"""joins.py: the files that join the certificates of a series T: TGlue_0, TGlue_1, .. and TRoots, out of the same first boxes and codes.
For every piece k there is one theorem ok_c<k>: the box is done, because its certificate is right and all its left-over boxes are done. The pieces are taken from the highest number down, so every left-over box comes before its piece; the first file
holds the highest numbers, every file imports the one before it. Behind the theorem of a first box stand one to three theorems that say it once more with the ends of the box written out, and carry it into the neighbouring chart."""
import certificates as C

MARK = dict(name='@', k='\x01', box='\x02', left='\x05', file='\x06', first='\x07', last='\x08', many='\x0b', cell='\x15', top='\x16', with_roots='\x17', top2='\x18')


def fill(t, **w):
    for m, x in w.items(): t = t.replace(MARK[m], str(x))
    return t


def lit(b): return ' '.join([C.lit(x) for x in b])


class Joins:
    """first, codes: as in certificates.py; row: [pieces a certificate file, pieces a joining file, number of the head, first boxes: piece -> [cell, boxes of the neighbouring charts (none, one or two), number of the wording]]; forms: heads and wordings; kind: piece -> 0 or 1 in a series whose certificate files are of two kinds"""

    def __init__(self, name, first, codes, row, forms, kind=None):
        self.name, self.first, self.codes, self.forms, self.kind = name, first, codes, forms, kind or {}; self.size, self.many, self.head, self.roots = row; self.head = forms['heads'][self.head]; self.K = len(codes)
        self.box = {}                                # the left-over boxes that other files close, where a wording asks which one it is
        if any('y' in c for c in codes): self.box = {k: [x[0] for x in p[3] if not x[2]] for k, p in enumerate(C.pieces(first, codes))}
        free = [k for k in range(self.K) if k not in first]; at = 0; self.kids = []; self.root = [None] * self.K      # what each piece leaves over: the number of the piece, or None for a box that other files close
        for k, c in enumerate(codes):
            if k in first: self.root[k] = k
            o = []; i = 0
            while i < len(c):
                d = c[i]
                if d == 'x': n = free[at]; at += 1; self.root[n] = self.root[k]; o.append(n)
                elif d == 'y': o.append(None)
                i += 2 + int(c[i + 1], 16) if d in '57' else 3 + int(c[i + 1], 16) + 16 * int(c[i + 2], 16) if d in '9r' else 1
            self.kids.append(o)

    def files(self): return ['Glue_%d' % i for i in range(-(-self.K // self.many))] + ['Roots'] * bool(self.head['roots'])

    def words(self, k):
        cell, top, w = self.roots[self.root[k]]; return cell, top, self.forms['wordings'][w]

    def glue(self, g):
        n = -(-self.K // self.many); last = self.K - self.many * g - 1; low = max(0, last - self.many + 1); h = self.head
        roots = any(low <= k <= last for k in self.first); out = [fill(h['comment'], file=g, many=n, first=low, last=last, with_roots='; root theorems' if roots else '')] + ['import %s\n' % x for x in h['imports'] + h['imports with first boxes'] * roots] + ['import %sGlue_%d\n' % (self.name, g - 1)] * (g > 0) + ['import %s_%d\n' % (self.name, i) for i in range(low // self.size, last // self.size + 1)] + [h['open']]
        for k in range(last, low - 1, -1):
            cell, tops, w = self.words(k); kids = self.kids[k]; t = w['with' if kids else 'without'][self.kind.get(k, 0)]; T = dict(zip(('top', 'top2'), [lit(x) for x in tops])); other = iter(self.box.get(k, ()))
            if kids: t = t.replace(MARK['left'], '    rcases hx with ' + ' | '.join(['rfl'] * len(kids)) + '\n' + ''.join(['    · exact ok_c%d%s\n' % (x, w['given']) if x is not None else '    · exact %s\n' % w['else'][[tuple(y) for y in tops].index(next(other))] for x in kids]))
            out.append(fill(t, k=k, **T))
            if k in self.first: out += [fill(x, k=k, cell=cell, box=lit(self.first[k][0]), **T) for x in w['root']]
        return (''.join(out) + h['end']).replace('@', self.name)

    def all_roots(self):
        h = self.head['roots']; R = sorted([self.roots[k][0] for k in self.first]); L = h['lines']
        return (fill(h['before'], many=len(R), file=-(-self.K // self.many) - 1) + ''.join([fill(x, cell=r) for r, x in ([(r, x) for x in L for r in R] if h['by line'] else [(r, x) for r in R for x in L])]) + h['after']).replace('@', self.name)

    def text(self, file): return self.all_roots() if file == 'Roots' else self.glue(int(file[5:]))
