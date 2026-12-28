"""groups.py: the leaves of one part are tested together: the records that they use, sorted by a tree of thresholds in the real and imaginary parts of the numbers e and f, so that only records of the same end group are compared.
part(US, G): US = for each of the 120 solutions the used records (number, rectangle of e, rectangle of f), G = the leaves (120 record numbers each, 65535 = none) -> the text of the lists and the text of the tree."""


def part(US, G):
    R = [(z, i, e, f) for z in range(len(US)) for i, e, f in US[z]]; n = len(R); Z = [r[0] for r in R]
    lo = [[r[2][0] for r in R], [r[2][2] for r in R], [r[3][0] for r in R], [r[3][2] for r in R]]; hi = [[r[2][1] for r in R], [r[2][3] for r in R], [r[3][1] for r in R], [r[3][3] for r in R]]
    LO = [[float(v) for v in c] for c in lo]; HI = [[float(v) for v in c] for c in hi]; end = []; pw = [float(k) ** 1.25 for k in range(n + 1)]
    def go(S, d):
        m = len(S)
        if m > 1 and d < 60 and any(Z[i] != Z[S[0]] for i in S):
            best = None
            for c in range(4):
                a, b = LO[c], HI[c]; l = sorted([a[i] for i in S]); h = sorted([b[i] for i in S]); q = 0; w = None; x = 0
                while x < m:
                    T = l[x]
                    while q < m and h[q] < T: q += 1
                    v = pw[x] + pw[m - q]
                    if w is None or v < w: w, wT = v, T
                    x += 1
                    while x < m and l[x] == T: x += 1
                if best is None or w < best[0]: best = (w, c, wT)
            if best[0] < .97 * m ** 1.25:
                c = best[1]; k = next(i for i in S if LO[c][i] == best[2]); T = lo[c][k]; a, b = lo[c], hi[c]; L = [i for i in S if a[i] < T]; H = [i for i in S if b[i] >= T or a[i] >= T]
                if len(L) < m and len(H) < m and L and H: l = go(L, d + 1); return '.n %d %d (%s) (%s)' % (c, T, l, go(H, d + 1))
        end.append(S); return '.z'
    t = go(list(range(n)), 0); place = {}
    for S in end:
        for i in S: place.setdefault(i, len(place))
    ix = {(r[0], r[1]): k for k, r in enumerate(R)}; mate = [0] * n
    for I in G:
        a = 0
        for z in range(len(I) - 1, -1, -1):
            if I[z] != 65535: k = ix[z, I[z]]; mate[k] |= a; a |= 1 << place[k]
    ex = [0] * n
    for S in end:
        for x in range(len(S)):
            i = S[x]; q = mate[i]; zi = Z[i]
            for y in range(x + 1, len(S)):
                j = S[y]
                if Z[j] != zi and not (q >> place[j]) & 1: ex[i] |= 1 << place[j]
    PP = []; k = 0
    for z in range(len(US)): PP.append('[' + ', '.join('(%d, %d, %d)' % (R[k + q][1], place[k + q], ex[k + q]) for q in range(len(US[z]))) + ']'); k += len(US[z])
    return '[' + ', '.join(PP) + ']', t
