import re
TOK = re.compile("\\(|\\)|-?[0-9]+|[A-Za-z_][A-Za-z0-9_.']*")
def tokens(s):
    out = []
    pos = 0
    for m in TOK.finditer(s):
        gap = s[pos:m.start()]
        assert gap.strip() == '', ('bad text', gap[:40])
        out.append(m.group(0))
        pos = m.end()
    assert s[pos:].strip() == ''
    return out
class P:

    def __init__(self, toks):
        self.t = toks
        self.i = 0

    def peek(self):
        return self.t[self.i]

    def take(self, x=None):
        v = self.t[self.i]
        assert x is None or v == x, (x, v, self.i)
        self.i += 1
        return v

    def int_(self):
        if self.peek() == '(':
            self.take('(')
            v = int(self.take())
            self.take(')')
        else:
            v = int(self.take())
        return v

    def node(self):
        self.take('(')
        h = self.take()
        if h == 'HRParTree.leaf':
            a, b, c, d = (self.int_(), self.int_(), self.int_(), self.int_())
            w = self.take()
            assert re.match("^[A-Za-z_][A-Za-z0-9_']*$", w), w
            self.take(')')
            return ('leaf', a, b, c, d, w)
        if h in ('HRParTree.splitX', 'HRParTree.splitT'):
            m = self.int_()
            L = self.node()
            R = self.node()
            self.take(')')
            return ('X' if h.endswith('X') else 'T', m, L, R)
        raise AssertionError('unexpected head %s' % h)
def lit(v):
    return '(%d)' % v
DEF = re.compile('^noncomputable def (tr_[0-9]+) : HRParTree ([A-Za-z0-9_]+) := (.*)$')
THM = re.compile('^theorem (tr_[0-9]+)_ok : (tr_[0-9]+)\\.checkCover ([A-Za-z0-9_]+) \\((-?[0-9]+)\\) \\((-?[0-9]+)\\) \\((-?[0-9]+)\\) \\((-?[0-9]+)\\) = true := by decide \\+kernel$')
def rewrite(lines):
    trees = {}
    out = []
    nleaf = nthm = 0
    for ln in lines:
        m = DEF.match(ln)
        if m:
            p = P(tokens(m.group(3)))
            tr = p.node()
            assert p.i == len(p.t)
            trees[m.group(1)] = (m.group(2), tr)
            out.append(ln)
            continue
        m = THM.match(ln)
        if m:
            name = m.group(1)
            assert m.group(2) == name
            leafT, tr = trees[name]
            chk = m.group(3)
            lo, hi, tlo, thi = (int(m.group(k)) for k in range(4, 8))
            leaves = []

            def walk(n, xl, xh, tl, th):
                if n[0] == 'leaf':
                    _, a, b, c, d, w = n
                    assert a - b == xl and a + b == xh and (c - d == tl) and (c + d == th), ('box mismatch', name, w)
                    j = len(leaves)
                    leaves.append('theorem %s_q%d_ok : (HRParTree.leaf %s %s %s %s %s : HRParTree %s).checkCover %s %s %s %s %s = true := by decide +kernel' % (name, j, lit(a), lit(b), lit(c), lit(d), w, leafT, chk, lit(xl), lit(xh), lit(tl), lit(th)))
                    return '%s_q%d_ok' % (name, j)
                kind, mid, L, R = n
                if kind == 'X':
                    assert xl < mid < xh
                    return '(hrParCover_splitX (by decide) (by decide) %s %s)' % (walk(L, xl, mid, tl, th), walk(R, mid, xh, tl, th))
                assert tl < mid < th
                return '(hrParCover_splitT (by decide) (by decide) %s %s)' % (walk(L, xl, xh, tl, mid), walk(R, xl, xh, mid, th))
            term = walk(tr, lo, hi, tlo, thi)
            out += leaves
            out.append('theorem %s_ok : %s.checkCover %s %s %s %s %s = true :=' % (name, name, chk, lit(lo), lit(hi), lit(tlo), lit(thi)))
            out.append('  ' + term)
            nleaf += len(leaves)
            nthm += 1
            continue
        assert not ln.startswith('theorem '), ('unparsed theorem', ln[:120])
        out.append(ln)
    return (out, nleaf, nthm)
