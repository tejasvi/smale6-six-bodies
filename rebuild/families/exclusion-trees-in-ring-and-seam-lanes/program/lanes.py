"""lanes.py: all files of one part of a lane, out of its box and one tree of cuts.
A box has five intervals with whole numbers as ends; a mask is the set of the labels that are still open on it. The tree is written in one row of digits of base 16 and letters, first the lower half of a cut, then the upper one:
0 .. 4 cut the interval with this number in two halves; 5 n and n digits (the lowest first): the labels of this mask are done, the rest goes on; 9 n m the same with n + 16 m digits; 6 done; 7 n and n digits: done by the region test with
this number; r n m the same with n + 16 m digits; h (and H) all eight labels done, by a test so dear that it always is a certificate of its own; l, m, .. : this box is closed by one more cut, a cover by discs (the letter names the test).
THE RULE that makes certificates of the tree: every label test costs 1, a region test 1, .06 or .02 by its number, h more than the limit (H still more), all else nothing. From the bottom up: where the two halves of a cut together cost more than the limit of the lane, the
dearer one (the lower one when they are equal) becomes a certificate of its own, then, if it is still too much, the other one too; the same where a label test on top of its tree would be too much. The certificates are numbered in the order
in which they are cut off; the last one is the box of the whole part."""
import sys

sys.setrecursionlimit(100000)


def lit(x):
    return '(%d)' % x if x < 0 else '%d' % x


def number(code, at, n):
    return int(code[at:at + n][::-1], 16) if n else 0


def size(code, at):
    """how many signs the step at this place takes"""
    d = code[at]
    return 2 + int(code[at + 1], 16) if d in '57' else 3 + int(code[at + 1], 16) + 16 * int(code[at + 2], 16) if d in '9r' else 1


def cut_up(code, box, mask, limit, dear, warm, out=None):
    """-> the certificates [(box, mask, code with x for what is left over, what is left over)] and the boxes with one more cut [(box, mask, letter)];
    what is left over: (True for a box with one more cut, its number, box, mask)"""
    out, more = [] if out is None else out, []

    def cut(t, left, b, a):
        out.append((b, a, t, left)); return 'x', [(False, len(out) - 1, b, a)]

    def go(at, b, a):
        d = code[at]
        if d < '5':
            i = 2 * int(d); m = (b[i] + b[i + 1]) // 2; low = b[:i + 1] + (m,) + b[i + 2:]; high = b[:i] + (m,) + b[i + 1:]
            at, l, cl, kl = go(at + 1, low, a); at, r, cr, kr = go(at, high, a)
            while cl + cr > limit:
                if cl >= cr and cl > 0: l, kl = cut(l, kl, low, a); cl = 0
                elif cr > 0: r, kr = cut(r, kr, high, a); cr = 0
                else: break
            return at, d + l + r, cl + cr, kl + kr
        if d == '6': return at + 1, d, 0.0, []
        if d in 'hH': return at + 1, '52ff6', limit + (1.0 if d == 'h' else 2.0), []
        n = size(code, at); t = code[at:at + n]
        if d in '7r':
            k = number(code, at + (2 if d == '7' else 3), n - (2 if d == '7' else 3)); return at + n, t, 1.0 if k in dear else 0.06 if k in warm else 0.02, []
        if d in '59':
            b2 = a & ~number(code, at + (2 if d == '5' else 3), n - (2 if d == '5' else 3)); at, u, cu, ku = go(at + n, b, b2)
            if cu + 1.0 > limit and cu > 0: u, ku = cut(u, ku, b, b2); cu = 0
            return at, t + u, cu + 1.0, ku
        more.append((b, a, d)); return at + 1, 'x', 0.0, [(True, len(more) - 1, b, a)]

    at, t, _, left = go(0, box, mask)
    if at != len(code): raise ValueError('the tree ends too early')
    out.append((box, mask, t, left)); return out, more


def box_text(b): return ' '.join([lit(x) for x in b])


def packed(code):
    """a tree as one number: its signs as the digits of base 16, the first one lowest; what is left over is the digit 8"""
    return '0x' + ((code.replace('x', '8').rstrip('0') or '0')[::-1])


def groups(sizes, limit):
    """numbers of things one after the other, a new group where the sum of the sizes would pass the limit"""
    out, g, s = [], [], 0
    for i, n in enumerate(sizes):
        if g and s + n > limit: out.append(g); g = []; s = 0
        g.append(i); s += n
    return out + [g] if g else out


class Part:
    """one part of a lane. form: the fixed lines of the files of its lane, with marks (see write_files.py); code, box: its tree; discs: for each box with one more cut the list of its discs (x, y, radius)"""

    def __init__(self, lane, part, form, code, box, discs):
        self.lane, self.part, self.form, self.discs = lane, str(part), form, discs
        self.cert, self.more = cut_up(code, box, 255, form['limit'], form['dear'], form['warm'])
        self.discs_in = groups([len(d) for d in discs], form['discs a file']) if discs else []; self.group_of = {i: n for n, g in enumerate(self.discs_in) for i in g}

    def files(self):
        """the names of all files behind lane_s<part>_"""
        c, n, g = len(self.cert), self.form['certificates a file'], self.form['joins a file']
        return ['C%d' % i for i in range(-(-c // n))] + ['G%d' % i for i in range(-(-c // g))] + ['M%d' % i for i in range(len(self.discs_in))]

    def text(self, file):
        k = int(file[1:]); return {'C': self.certificates, 'G': self.joins, 'M': self.covers}[file[0]](k)

    def fill(self, t, **w):
        for m, x in w.items(): t = t.replace(MARK[m], str(x))
        return t.replace(MARK['part'], self.part).replace(MARK['lane'], self.lane)

    def certificates(self, k):
        n = self.form['certificates a file']; r = range(n * k, min(n * k + n, len(self.cert))); f = self.form['C']; out = [self.fill(f['before'], first=r[0], last=r[-1], many=len(r))]
        for i in r:
            b, a, t, left = self.cert[i]
            out.append(self.fill(f['line'], k=i, box=box_text(b), mask=a, tree=packed(t), left=', '.join(['(%s, %d)' % (self.form['box'].replace(MARK['box'], box_text(x)), y) for _, _, x, y in left])))
        return ''.join(out) + self.fill(f['after'])

    def joins(self, k):
        n = self.form['joins a file']; r = range(n * k, min(n * k + n, len(self.cert))); f = self.form['G']; c = self.form['certificates a file']; s = '%s_s%s_' % (self.lane, self.part)
        need = [self.lane + '_S'] + [s + 'G%d' % (k - 1)] * (k > 0) + [s + 'C%d' % i for i in range(r[0] // c, r[-1] // c + 1)] + [s + 'M%d' % i for i in sorted({self.group_of[x[1]] for j in r for x in self.cert[j][3] if x[0]})]
        out = [self.fill(f['before'], file=k), ''.join(['import %s\n' % x for x in need]), self.fill(f['open'])]
        for i in r:
            b, a, _, left = self.cert[i]; h = 'memNilL'
            for more, j, _, _ in reversed(left): h = '(memConsL (%s_s%s_%d) %s)' % ('lamKill' if more else 'ok', self.part, j, h)
            out.append(self.fill(f['line'], k=i, box=box_text(b), mask=a, chain=h))
        if r[-1] == len(self.cert) - 1: out.append(self.fill(f['last'], k=r[-1], box=box_text(self.cert[-1][0])))
        return ''.join(out) + self.fill(f['after'])

    def covers(self, k):
        g = self.discs_in[k]; f = self.form['M']; out = [self.fill(f['before'], many=len(g), discs=sum([len(self.discs[i]) for i in g]))]
        for i in g:
            b, a, letter = self.more[i]; D = self.discs[i]; w = f[letter]; x = box_text(b); h = 'List.forall_mem_nil _'
            for j in range(len(D) - 1, -1, -1): h = 'List.forall_mem_cons.mpr ⟨ball_s%s_%d_%d, %s⟩' % (self.part, i, j, h)
            out.append(self.fill(w['first'], k=i, discs=', '.join(['((%d), (%d), %d)' % d for d in D])))
            out += [self.fill(w['disc'], k=i, file=j, box=x, x=d[0], y=d[1], radius=d[2]) for j, d in enumerate(D)]
            out.append(self.fill(w['rest'], k=i, box=x, mask=a, chain=h))
        return ''.join(out) + self.fill(f['after'])


MARK = dict(lane='@', k='\x01', box='\x02', tree='\x03', mask='\x04', left='\x05', file='\x06', first='\x07', last='\x08', many='\x0b', part='\x0c', chain='\x0e', discs='\x0f', x='\x10', y='\x11', radius='\x12')
