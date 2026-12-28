#!/usr/bin/env python3
"""tubes pole_prog_v1.py: mirror of FCPO.ScaV1.sca (Lean), instruction by instruction: sca(rc, ra, rb) -> (instructions, outputs), tuples ('v', i) ('c', a, b) ('a', i, j) ('s', i, j) ('m', i, j) ('k', i, kr, ki) ('d', n, m, e)"""
import sys; sys.path.insert(0, './tubes/pkt/py'); sys.path.insert(0, './tubes/pole2/py')
import pk_prog_v2 as PP
import pole_lib_v3 as L3


def sca(rc, ra, rb):
    c3 = lambda c: [(int(x[0]), 0, int(x[1])) for x in c]  # noqa: E731
    P, a = PP.horn(c3(rc), [('v', 0), ('v', 1), ('v', 2)]); P, b = PP.horn(c3(ra), P); P, c = PP.horn(c3(rb), P); n = len(P)
    P = P + [('m', 1, b), ('a', a, n), ('c', 1, 0), ('m', 2, c), ('s', n + 2, n + 3), ('c', 0, 0)]; n0 = len(P); I, out = L3.body(); q = []
    for t in I:
        o = t[0]
        if o == 'v': q.append({1: ('a', n + 1, n + 5), 2: ('a', n + 4, n + 5)}.get(t[1], ('v', t[1])))
        elif o in 'cd': q.append(tuple(t))
        elif o in 'asm': q.append((o, t[1] + n0, t[2] + n0))
        else: q.append((o, t[1] + n0) + tuple(t[2:]))
    return P + q, [x + n0 for x in out], n0


def run(I, out, args):
    v = []
    for t in I:
        o = t[0]
        v.append(args[t[1]] if o == 'v' else complex(t[1], t[2]) if o == 'c' else complex(t[1], t[2]) / 2 ** t[3] if o == 'd' else v[t[1]] + v[t[2]] if o == 'a' else v[t[1]] - v[t[2]] if o == 's' else v[t[1]] * v[t[2]] if o == 'm' else complex(t[2], t[3]) * v[t[1]])
    return [v[k] for k in out]


if __name__ == '__main__':
    import random
    r = random.Random(1); rc, ra, rb = [[[r.randrange(-2 ** 22, 2 ** 22), 24] for _ in range(5)] for _ in range(3)]; I, out, n0 = sca(rc, ra, rb); B, bo = L3.body(); J, jo = L3.sca(rc, ra, rb); w = 0
    for _ in range(5):
        a = [r.uniform(.1, .9) for _ in range(3)] + [complex(r.gauss(0, 1), r.gauss(0, 1)) for _ in range(6)]; t = [a[0], L3.pol(rc, a[0]) + a[1] * L3.pol(ra, a[0]), 1 - a[2] * L3.pol(rb, a[0])] + a[3:]
        x, y, z = run(I, out, a), run(B, bo, t), run(J, jo, a); w = max(w, max(abs(p - q) / (1 + abs(q)) for p, q in zip(x, y)), max(abs(p - q) / (1 + abs(q)) for p, q in zip(z, y)))
    print('instructions', len(I), 'prefix', n0, 'largest relative difference against the body at the true parameters %.1e' % w)
