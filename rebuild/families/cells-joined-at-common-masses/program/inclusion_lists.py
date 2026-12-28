# inclusion_lists.py: the two lists behind every  MWGL.incl_of_L na da nc dc D [..] [..]  are functions of the numbers in front of them.
# A point has the scaled coordinates (s_i, a_i) / d in a cell (s_i = 1 for a negative one).  The list has one entry (sign, value) for every monomial (i, j, k) of
# total degree at most D, in the order: total degree, then i falling, then j falling;  value = d^(D-i-j-k) a_1^i a_2^j a_3^k,  sign = parity of the negative factors.
import re
HEAD = r'MWGL\.incl_of_L \(\((\d), (\d+)\), \((\d), (\d+)\), \((\d), (\d+)\)\) (\d+) \(\((\d), (\d+)\), \((\d), (\d+)\), \((\d), (\d+)\)\) (\d+) (\d+) '
WITH = re.compile('(' + HEAD + r')(\[[^\[\]]*\]) (\[[^\[\]]*\])')
CUT = re.compile('(' + HEAD + ')@ @')
MON = {}


def monomials(D):
    if D not in MON: MON[D] = [(i, j, s - i - j) for s in range(D + 1) for i in range(s, -1, -1) for j in range(s - i, -1, -1)]
    return MON[D]


def powers(x, D):
    p = [1]
    for _ in range(D): p.append(p[-1] * x)
    return p


def weights(n, d, D):
    (s1, a1), (s2, a2), (s3, a3) = n; p1, p2, p3, q = powers(a1, D), powers(a2, D), powers(a3, D), powers(d, D)
    return '[%s]' % ', '.join(['(%d, %d)' % ((s1 * i + s2 * j + s3 * k) % 2, q[D - i - j - k] * p1[i] * p2[j] * p3[k]) for i, j, k in monomials(D)])


def lists(m):
    g = [int(x) for x in m.groups()[1:16]]; D = g[14]
    return weights(((g[0], g[1]), (g[2], g[3]), (g[4], g[5])), g[6], D) + ' ' + weights(((g[7], g[8]), (g[9], g[10]), (g[11], g[12])), g[13], D)


def fill(t): return CUT.sub(lambda m: m.group(1) + lists(m), t)


def cut(t): return WITH.sub(lambda m: m.group(1) + '@ @' if int(m.group(16)) <= 12 and lists(m) == m.group(17) + ' ' + m.group(18) else m.group(0), t)
