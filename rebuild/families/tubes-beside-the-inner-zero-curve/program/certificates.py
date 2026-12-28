"""certificates.py: a certificate from its line of data/boxes.tsv.zst, and the other way round.

A certificate is written in five fields: degrees and width (cd,yd,gR,gM,w: degree of the centre, of the inverse, of the two exact checks, bits of a
coefficient in Lean), box (centre and half widths, integers at scale 2^64), constant terms of the centre (twelve integers), the radii, and the deviations: one
sign for every coefficient of the centre and of the inverse. series.py predicts a coefficient v; its unit u is the last place of a double of this
size (at least 1). A point: the coefficient is the rounded v; a letter: it is k u more, a = 1, b = 2, .. z = 26, A = -1, .. Z = -26; (n): it is n more."""
import series

ONE = 1 << 64


def rounded(v):
    return int(round(v * ONE))


def unit(n):
    return 1 << max(0, abs(n).bit_length() - 53)


def sign(want, v):
    p = rounded(v)
    d = want - p
    if d == 0:
        return '.'
    k, r = divmod(d, unit(p))
    if r == 0 and -26 <= k <= 26:
        return chr(96 + k) if k > 0 else chr(64 - k)
    return '(%d)' % d


def reader(s):
    """the deviations one after the other, for the predicted values given to it"""
    i = [0]

    def one(v):
        p, c = rounded(v), s[i[0]]
        i[0] += 1
        if c == '.':
            return p, v
        if c == '(':
            e = s.index(')', i[0])
            p += int(s[i[0]:e])
            i[0] = e + 1
        else:
            p += unit(p) * (ord(c) - 96 if c >= 'a' else 64 - ord(c))
        return p, p / ONE
    return one


def split(p):
    return [int(x) for x in p.split(',')]


def start(x0):
    return [complex(x0[2 * j] / ONE, x0[2 * j + 1] / ONE) for j in range(6)]


def read(fields, frame):
    """fields: the five fields of a certificate"""
    cd, yd, gR, gM, w = split(fields[0])
    b, x0, r = split(fields[1]), split(fields[2]), split(fields[3])
    pc, h = b[:3], b[3:]
    centre, half = [v / ONE for v in pc], [v / ONE for v in h]
    one = reader(fields[4])
    X, mended = [], []
    for re, im in series.centre_series(frame['ins'], frame['out'], centre, half, start(x0), cd):
        a, c = [one(v) for v in re], [one(v) for v in im]
        X.append([[v[0] for v in a], [v[0] for v in c]])
        mended.append(([v[1] for v in a], [v[1] for v in c]))
    Y = [[[[one(v)[0] for v in part] for part in p] for p in row] for row in series.inverse_series(frame['ins'], frame['out'], centre, half, mended, yd)]
    return dict(pc=pc, h=h, rR=r, cd=cd, yd=yd, gR=gR, gM=gM, w=w, X=X, Y=Y)


def write(c, frame):
    """the five fields of a certificate"""
    centre, half = [v / ONE for v in c['pc']], [v / ONE for v in c['h']]
    x0 = [part[0] for p in c['X'] for part in p]
    s, mended = [], []
    for (re, im), want in zip(series.centre_series(frame['ins'], frame['out'], centre, half, start(x0), c['cd']), c['X']):
        m = []
        for part, wp in zip((re, im), want):
            s += [sign(n, v) for v, n in zip(part, wp)]
            m.append([v if rounded(v) == n else n / ONE for v, n in zip(part, wp)])
        mended.append(tuple(m))
    for row, wr in zip(series.inverse_series(frame['ins'], frame['out'], centre, half, mended, c['yd']), c['Y']):
        for p, want in zip(row, wr):
            for part, wp in zip(p, want):
                s += [sign(n, v) for v, n in zip(part, wp)]
    j = lambda v: ','.join(str(x) for x in v)
    return [j([c['cd'], c['yd'], c['gR'], c['gM'], c['w']]), j(c['pc'] + c['h']), j(x0), j(c['rR']), ''.join(s)]
