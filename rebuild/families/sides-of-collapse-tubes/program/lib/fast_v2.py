import re, sys, os
RX = re.compile(r'^(theorem \w+ : chkF [^\n]* (\d+) (\w+) (\w+) (\w+) (\d+) = true := )(by decide \+kernel|CB2O\.chkF_fast \d+ \(by decide \+kernel\))$', re.M)
def text(s):
    k = [0, 0]
    def f(z):
        d, P, t = int(z.group(2)), int(z.group(6)), z.group(7)
        if d <= 6 and t.startswith('by'): k[0] += 1; return '%sCB2O.chkF_fast %d (by decide +kernel)' % (z.group(1), max(200, P.bit_length() + 120))
        if d > 6 and not t.startswith('by'): k[1] += 1; return z.group(1) + 'by decide +kernel'
        return z.group(0)
    t = RX.sub(f, s)
    if k[0] and 'import CB2O.ShiftFastV1' not in t: i = t.index('\nimport ') if not t.startswith('import ') else -1; j = t.index('\n', i + 1); t = t[:j] + '\nimport CB2O.ShiftFastV1' + t[j:]
    return t, k[0] + k[1], k
if __name__ == '__main__':
    n = a = b = 0
    for p in (l.strip() for l in sys.stdin) if sys.argv[1:] == ['-'] else sys.argv[1:]:
        s = open(p).read(); t, c, k = text(s)
        if c: open(p + '.new', 'w').write(t); os.replace(p + '.new', p); n += 1; a += k[0]; b += k[1]
    print('files changed', n, 'lines made fast', a, 'lines put back', b)
