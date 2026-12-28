PAIRS = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
Z = (0, 0, 0)


def pmon(k=(1, 0), m=Z, e=()): return {(tuple(m), tuple(sorted(e))): tuple(k)}


def padd(*ps):
    r = {}
    for p in ps:
        for q, k in p.items():
            a = r.get(q, (0, 0)); r[q] = (a[0] + k[0], a[1] + k[1])
    return {q: k for q, k in r.items() if k != (0, 0)}


def pmul(a, b):
    r = {}
    for (m, e), k in a.items():
        for (n, f), l in b.items():
            q = (tuple(x + y for x, y in zip(m, n)), tuple(sorted(e + f))); c = r.get(q, (0, 0))
            r[q] = (c[0] + k[0] * l[0] - k[1] * l[1], c[1] + k[0] * l[1] + k[1] * l[0])
    return {q: k for q, k in r.items() if k != (0, 0)}


def pneg(a): return {q: (-k[0], -k[1]) for q, k in a.items()}


ONE = pmon()


def U(j): return pmon(e=(j,))


def MASS(i): return ONE if i == 0 else pmon(m=tuple(int(k == i - 1) for k in range(3)))


def terms(p): return [(k, m, list(e)) for (m, e), k in sorted(p.items(), key=lambda t: (len(t[0][1]), t[0]))]


def rows(r, Q=(), sg=0):

    Q = tuple(Q)
    if r is None:
        W = [pmul(MASS(i), U(i)) for i in range(4)]
        O = [(padd(ONE, pmul(U(i), U(j))), ONE) for i, j in PAIRS]
    else:
        D = U(r) if not sg else padd(pmon((0, sg)), pmon((0, sg), e=(r,)))
        D2 = pmul(D, D); num = lambda j: padd(U(j), pneg(ONE))
        W = [pmul(MASS(i), D2) if i == r else pmul(MASS(i), num(i)) if i in Q else pmul(MASS(i), pmul(U(i), D)) for i in range(4)]
        O = []
        for i, j in PAIRS:
            qi, qj = i in Q, j in Q
            if qi and qj:
                O.append((padd(D2, pmul(num(i), num(j))), D2))
            elif i == r and qj or j == r and qi:
                O.append((U(j if i == r else i), ONE))
            elif qi or qj:
                a, b = (i, j) if qi else (j, i)
                O.append((padd(D, pmul(num(a), U(b))), D))
            elif r in (i, j):
                O.append((padd(ONE, pmul(D, U(j if i == r else i))), ONE))
            else:
                O.append((padd(ONE, pmul(U(i), U(j))), ONE))
    R = lambda a, b: U(4 + PAIRS.index((min(a, b), max(a, b))))
    out = [('S', terms(padd(*W)))]
    for q in range(6):
        out.append(('P', 4 + q, terms(O[q][0]), terms(O[q][1])))
    E0 = padd(*[pmul(W[b], R(0, b)) for b in (1, 2, 3)])
    for a in (1, 2, 3):
        out.append(('S', terms(padd(padd(*[pmul(W[b], R(a, b)) for b in range(4) if b != a]), pneg(E0)))))
    return out


def name(r, Q, sg): return 'rows_r%d_q%s%s' % (r, ''.join(map(str, Q)), '' if not sg else '_ep' if sg > 0 else '_em')


def lean_tm(t): return '⟨(%d, %d), (%d, %d, %d), [%s]⟩' % (t[0][0], t[0][1], *t[1], ', '.join(map(str, t[2])))


def lean_rows(rs):
    L = []
    for w in rs:
        if w[0] == 'S':
            L.append('.S [%s]' % ', '.join(lean_tm(t) for t in w[1]))
        else:
            L.append('.P %d [%s] [%s]' % (w[1], ', '.join(lean_tm(t) for t in w[2]), ', '.join(lean_tm(t) for t in w[3])))
    return '[' + ',\n    '.join(L) + ']'


if __name__ == '__main__':
    import sys
    r, Q, sg = int(sys.argv[1]), tuple(int(x) for x in sys.argv[2].split(',')), int(sys.argv[3])
    print('def %s : List Row :=\n   %s' % (name(r, Q, sg), lean_rows(rows(r, Q, sg))))
