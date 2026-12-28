#!/usr/bin/env python3
"""ey_tree_v1.py LINES OUT NP [NMAX=60000] [DMAX=45] (input 3, hD; after the ex_tree_v1.py): trees of boxes for the test numEY = sharp exact mass not real (imF), or the exact mass (imE), or the size test (numAG), in the exact integer twin.
SHARP MASS (certificates with large |e|): from the rows with f = 1/e, N = a^2 + r: sg = s f solves sg^3 N = a^2 f^3 + r (row 1), C = s z solves C^2 (R + N)(N sg^2 + R) = R N sg^2 (row 4), and
   m (1 - f^3) = ((s q f)^3 - p^3)(1 + R + r / a^2) - (N + R)(C^3 - p^3). a is known to 1e-12, e and s only to 1e-4: sg and C are improved by one secant step round the centre form of the certificate's own value, so the radii of e and s drop out to second order.
OUT as in ex_tree_v1.py: name, closed, leaves, evaluations, leaves by kind (f, i, a), tree"""
import sys, os, collections, multiprocessing as mp, time
sys.dont_write_bytecode = True; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import klf as K, numr_v1 as N
T = 1 << 64; mul, add, sub, inv, neg, ONE = K.mul, K.add, K.sub, K.inv, K.neg, K.ONE
def ctr(f): return f[:5] + (0,)
def massF(r, R, a, e, s, p, q, z):
    A2 = mul(a, a); y = inv(A2); f = inv(e); f3 = mul(mul(f, f), f); iD = inv(sub(ONE, f3)); NN = add(A2, r); NR = add(NN, R)
    sg = mul(s, f); c = ctr(sg); c2 = mul(c, c); g = add(c, mul(sub(mul(add(mul(A2, f3), r), inv(NN)), mul(c2, c)), inv(add(mul(sg, add(sg, c)), c2)))); g2 = mul(g, g)
    Q = mul(mul(mul(R, NN), g2), inv(mul(NR, add(mul(NN, g2), R)))); C0 = mul(s, z); d = ctr(C0); C = add(d, mul(sub(Q, mul(d, d)), inv(add(C0, d))))
    v = mul(mul(s, q), f); p3 = mul(mul(p, p), p); L = add(add(ONE, R), mul(r, y))
    return mul(iD, sub(mul(sub(mul(mul(v, v), v), p3), L), mul(NR, sub(mul(mul(C, C), C), p3))))
def imE(r, R, a, e, s, p, q, z):
    A2 = mul(a, a); y = inv(A2); f = inv(e); f2 = mul(f, f); f3 = mul(f2, f); D3 = sub(ONE, f3); iD = inv(D3); NN = add(A2, r); s2 = mul(s, s); RR = mul(R, R); NR = sub(mul(mul(NN, NN), mul(s2, f2)), RR); iN = inv(NR)
    v = mul(mul(s, q), f); dq = sub(mul(mul(v, v), v), mul(mul(p, p), p)); Ny = mul(NN, y); Dl = sub(mul(mul(Ny, Ny), s2), RR); Ph = sub(add(add(ONE, R), mul(r, y)), mul(mul(add(NN, R), Dl), iN)); m = mul(mul(dq, iD), Ph)
    return m
def ev(pc, h, P, B, kinds='fia'):
    F = K.mons(B); r = K.parLF(1, pc[0], h[0], B[0], B[1]); R = add(ONE, mul(r, K.parLF(2, pc[1], h[1], B[2], B[3]))); u = [K.cplf(x, F) for x in P]; g = 0.0
    for k, fn in (('f', massF), ('i', imE)):
        if k not in kinds: continue
        try:
            m = fn(r, R, *u); i, s = abs(m[0][1]), K.sim(m); g = max(g, i / (s + 1.))
            if s < i: return k, g, u
        except (K.Fail, ZeroDivisionError): pass
    if 'a' in kinds:
        try:
            if N.numAG(r, R, *u): return 'a', 9.0, u
        except (K.Fail, ZeroDivisionError): pass
    return None, g, u
def one(a):
    l, NMAX, DMAX, kinds = a; nm, sd, cls, nu, pc, h, P = N.parse(l); n = [0]; how = collections.Counter(); out = []; sys.setrecursionlimit(10000)
    def rec(B, dep, E):
        w, g, u = E
        if w: how[w] += 1; out.append(w); return True
        if dep >= DMAX or n[0] > NMAX: return False
        v = [sum(K.nU(f[1 + a]) / (K.nU(f[0]) + 1.) for f in u) for a in range(3)]; c = []
        for ax in range(3):
            if B[2 * ax + 1] & 1: continue
            x, y = K.halves(B, ax); ex, ey = ev(pc, h, P, x, kinds), ev(pc, h, P, y, kinds); n[0] += 2; c.append(((min(ex[1], ey[1]) if min(ex[1], ey[1]) > 1e-6 else 0, v[ax]), ax, x, y, ex, ey))
        if not c: return False
        _, ax, x, y, ex, ey = max(c, key=lambda t: t[0]); out.append('n%d' % (ax + 1)); return rec(x, dep + 1, ex) and rec(y, dep + 1, ey)
    ok = rec(N.FULL, 0, ev(pc, h, P, N.FULL, kinds)); return '\t'.join([nm, '1' if ok else '0', str(sum(how.values())), str(n[0]), ' '.join('%s:%d' % x for x in sorted(how.items())), ' '.join(out) if ok else '-'])
if __name__ == '__main__':
    ln, out, NP = sys.argv[1], sys.argv[2], int(sys.argv[3]); o = dict(x.split('=', 1) for x in sys.argv[4:]); seen = set(); J = []
    for l in open(ln):
        f = l.split(' ', 2)
        if f[1] == 'S' and f[0] not in seen: seen.add(f[0]); J.append((l, int(o.get('NMAX', 60000)), int(o.get('DMAX', 45)), o.get('KINDS', 'fia')))
    t0 = time.time(); n = k = b = 0
    with mp.get_context('fork').Pool(NP) as PO, open(out, 'w') as g:
        for r in PO.imap_unordered(one, J, 1):
            g.write(r + '\n'); g.flush(); f = r.split('\t', 4); n += 1; k += f[1] == '1'; b += int(f[2]) if f[1] == '1' else 0
    print('certificates', n, 'closed', k, 'leaves', b, 'sec %d' % (time.time() - t0))
