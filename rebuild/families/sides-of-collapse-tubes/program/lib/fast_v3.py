import re, sys, os
RX = re.compile(r'^(theorem \w+ : chkF [^\n]* (\d+) (\w+) (\w+) (\w+) (\d+) = true := )(by decide \+kernel|CB2O\.chkF_fast8? \d+ \(by decide \+kernel\))$', re.M)
def text(s):
    k = [0, 0, 0]
    def f(z):
        d, P = int(z.group(2)), int(z.group(6)); w = 'chkF_fast' if d <= 6 else 'chkF_fast8'
        if d > 8: return z.group(1) + 'by decide +kernel'
        n = 'CB2O.%s %d (by decide +kernel)' % (w, max(200, P.bit_length() + 120)); k[2] += n != z.group(7); k[d > 6] += 1; return z.group(1) + n
    t = RX.sub(f, s)
    for i, m in ((0, 'CB2O.ShiftFastV1'), (1, 'CB2O.ShiftFastV2')):
        if k[i] and 'import ' + m not in t: a = t.index('\nimport ') if not t.startswith('import ') else -1; j = t.index('\n', a + 1); t = t[:j] + '\nimport ' + m + t[j:]
    return t, k[2], k
if __name__ == '__main__':
    n = a = b = c = 0
    for p in (l.strip() for l in sys.stdin) if sys.argv[1:] == ['-'] else sys.argv[1:]:
        s = open(p).read(); t, m, k = text(s)
        if t != s: open(p + '.new', 'w').write(t); os.replace(p + '.new', p); n += 1; a += k[0]; b += k[1]; c += m
    print('files changed', n, 'lines changed', c, '| lines of degree <= 6:', a, 'degree 7, 8:', b)
