"""lines.py: gives texts back out of patterns of lines and rules for their numbers.

A line is a pattern with numbers in it; a part of a line that repeats the beginning of the module's own name is a mark too.  Every pattern stands once in the row "pattern", in the order in which the patterns
appear (\\x01 = a number, \\x02 and a sign = a number with that many digits, zeros in front, \\x03 and a letter = the beginning of the name, \\x04 = a number of the row "long").  Row "next": which pattern comes
next, told by its place among the patterns that have followed the same three lines before (below 100) or the same one line (100 and more), the one used last in front; 254 = its number stands in the row "which";
255 = a new one.  Row "rule": how a number is found: 0 = by the rule that was right at this place of the pattern last time, 1 .. 12 = by one of the rules of State.guess, 13 and 14 = the last number at this place
plus or minus a number of the row "diff"."""
import re
RULES = 12
def bounds(name):
    """the places in a name where letters, digits and signs change"""
    k = lambda c: 0 if c.isdigit() else 1 if c.isalpha() else 2
    return [i for i in range(1, len(name)) if k(name[i]) != k(name[i - 1])] + [len(name)]
class Names:
    """parts of a line that repeat the beginning of the module's name"""
    def __init__(s, name): s.n = name; s.b = [i for i in bounds(name) if i >= 5]
    def back(s, p): return re.sub('\x03(.)', lambda m: s.n[:s.b[ord(m[1]) - 65]], p, flags=re.S) if '\x03' in p else p
def halves(a, n, P, leaf):
    """a proof for the n numbers from a on, cut in the middle again and again; leaf = the part for one number, which stands there as \\x07"""
    if n == 1: return '(PackW.allR_one %s %d %s)' % (P, a, leaf.replace('\x07', str(a)))
    m = n // 2; return '(PackW.allR_split %s %d %d %d %d %d rfl rfl\n    %s\n    %s)' % (P, a, m, n - m, a + m, n, halves(a, m, P, leaf), halves(a + m, n - m, P, leaf))
def unfold(t):
    """a line \\x05 P \\x06 leaf \\x06 n \\x06 stands for such a proof"""
    return re.sub('\x05([^\x06]*)\x06([^\x06]*)\x06(\\d+)\x06', lambda m: halves(0, int(m[3]), m[1], m[2]), t) if '\x05' in t else t
class State:
    """what reader and writer know after the lines so far"""
    def __init__(s): s.pat = []; s.no = {}; s.n3 = {}; s.n1 = {}; s.slot = {}; s.last = [0, 0, 0, 0]; s.run = {}; s.many = []
    def start(s): s.c = (-1, -1, -1); s.last = [0, 0, 0, 0]; s.first = s.above = s.end = 0
    def follow(s):
        """the patterns that may come next, the likeliest first"""
        a = s.n3.get(s.c); b = s.n1.get(s.c[2]); return a, b
    def step(s, p):
        q = s.c[2]; s.begin = int(q != p); s.above = s.first; s.end = s.last[0]; s.m = s.many[q] if q >= 0 else 1; s.p = p          # begin = the first of several lines of the same pattern; m = how many cases the line before it tells apart
        for d, k in ((s.n3, s.c), (s.n1, s.c[2])):
            v = d.setdefault(k, [])
            if p in v:
                i = v.index(p)
                if i: v.insert(0, v.pop(i))
            else: v.insert(0, p)
        s.c = (s.c[1], s.c[2], p)
    def guess(s, z):
        """the values that the rules give at the place z = [last value, one before it, rule used last inside of a run of lines, rule used last at its beginning]"""
        a, b, L = z[0], z[1], s.last; return (L[0], a, a + 1, a - 1, 2 * a - b, L[1], L[2], s.first, L[0] + 1, s.run.get(s.p, 0) - s.m, s.above, s.end)
    def saw(s, z, v): z[1] = z[0]; z[0] = v; L = s.last; L[3] = L[2]; L[2] = L[1]; L[1] = L[0]; L[0] = v
def decode(s_, want=None):
    """the pairs again; s_ = the rows"""
    S = s_.S; s = State(); P = iter(S['next']); C = iter(S.get('rule', [])); X = iter(S.get('which', [])); D = iter(S.get('diff', [])); L_ = iter(S.get('long', [])); Q = iter(S.get('pattern', [])); parts = []; mark = re.compile('\x01|\x04|\x02.', re.S)
    for name, k in zip(S['name'], S['lines']):
        N = Names(name); s.start(); out = []; w = want is None or want(name)
        for _ in range(k):
            c = next(P)
            if c == 255: i = len(parts); p = next(Q); q = mark.split(p); s.many.append(p.count('rfl') or 1); parts.append((q[0], [(x, int(x[1]) if x[0] == '\x02' else 0, y) for x, y in zip(mark.findall(p), q[1:])]))
            elif c == 254: i = next(X)
            else: a, b = s.follow(); i = a[c] if c < 100 else b[c - 100]
            s.step(i); h, M = parts[i]; l = [h]; f = True; j = 0
            for x, width, y in M:
                if x == '\x04': l.append(next(L_)); l.append(y); continue
                z = s.slot.get((i, j))
                if z is None: z = s.slot[i, j] = [0, 0, 0, 0]
                j += 1; r = next(C); e = 2 + s.begin
                if r == 0: v = s.guess(z)[z[e]]
                elif r <= RULES: v = s.guess(z)[r - 1]; z[e] = r - 1
                else: v = z[0] + (next(D) if r == RULES + 1 else -next(D))
                s.saw(z, v)
                if f:
                    s.first = v; f = False
                    if s.begin: s.run[i] = v
                l.append(str(v) if not width else str(v).rjust(width, '0')); l.append(y)
            if w: out.append(N.back(''.join(l)))
        if w: yield name, unfold('\n'.join(out))
