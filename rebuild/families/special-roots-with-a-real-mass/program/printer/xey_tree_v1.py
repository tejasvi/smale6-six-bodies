#!/usr/bin/env python3
"""xey_tree_v1.py LINES OUT NP [NMAX=60000] [DMAX=45] [KINDS=fx] (2026-12-24; input 3, hD; after the earlier ey_tree_v1.py): SPECIAL ROOTS certSetX true (unknowns a E S P Q Z; plain numbers e = 1 / E, s = S / E, p = P E, q = Q E, z = Z E):
the sharp exact mass is not real.  With f = 1 / e = E, s f = S, s z = S Z, s q f = S Q E nothing is divided by E or S:
   N = a^2 + r;  S^3 N = a^2 E^3 + r (row 1);  C = S Z:  C^2 (R + N)(N S^2 + R) = R N S^2 (row 4);
   m (1 - E^3) = ((S Q E)^3 - (P E)^3)(1 + R + r / a^2) - (N + R)(C^3 - (P E)^3).
S and C improved by one secant step round the centre form of the certificate's own value.   kinds: f = this, x = numXT with the earlier sharper size (numr_x2 replaces szE)"""
import sys, os, collections, multiprocessing as mp, time
sys.dont_write_bytecode = True; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import klf as K, numr_v1 as N, numr_x2 as N2
T = 1 << 64; mul, add, sub, inv, neg, ONE = K.mul, K.add, K.sub, K.inv, K.neg, K.ONE
def ctr(f): return f[:5] + (0,)
def massX(r, R, a, E, S, P, Q, Z):
    A2 = mul(a, a); y = inv(A2); f3 = mul(mul(E, E), E); iD = inv(sub(ONE, f3)); NN = add(A2, r); NR = add(NN, R)
    c = ctr(S); c2 = mul(c, c); g = add(c, mul(sub(mul(add(mul(A2, f3), r), inv(NN)), mul(c2, c)), inv(add(mul(S, add(S, c)), c2)))); g2 = mul(g, g)
    W = mul(mul(mul(R, NN), g2), inv(mul(NR, add(mul(NN, g2), R)))); C0 = mul(S, Z); d = ctr(C0); C = add(d, mul(sub(W, mul(d, d)), inv(add(C0, d))))
    v = mul(mul(g, Q), E); p = mul(P, E); p3 = mul(mul(p, p), p); L = add(add(ONE, R), mul(r, y))
    return mul(iD, sub(mul(sub(mul(mul(v, v), v), p3), L), mul(NR, sub(mul(mul(C, C), C), p3))))
def ev(pc, h, P, B, kinds='fx'):
    F = K.mons(B); r = K.parLF(1, pc[0], h[0], B[0], B[1]); R = add(ONE, mul(r, K.parLF(2, pc[1], h[1], B[2], B[3]))); u = [K.cplf(x, F) for x in P]; g = 0.0
    if 'f' in kinds:
        try:
            m = massX(r, R, *u); i, s = abs(m[0][1]), K.sim(m); g = max(g, i / (s + 1.))
            if s < i: return 'f', g, u
        except (K.Fail, ZeroDivisionError): pass
    for k, fn in (('x', N.numXT),):
        if k in kinds:
            try:
                if fn(r, R, *u): return k, 9.0, u
            except (K.Fail, ZeroDivisionError): pass
    return None, g, u
def one(a):
    l, NMAX, DMAX, kinds = a; nm, sd, cls, nu, pc, h, P = N.parse(l); n = [0]; how = collections.Counter(); out = []; sys.setrecursionlimit(10000); bad = []
    def rec(B, dep, E):
        w, g, u = E
        if w: how[w] += 1; out.append(w); return True
        if dep >= DMAX or n[0] > NMAX: bad.append((B, g)); return False
        v = [sum(K.nU(f[1 + a]) / (K.nU(f[0]) + 1.) for f in u) for a in range(3)]; c = []
        for ax in range(3):
            if B[2 * ax + 1] & 1: continue
            x, y = K.halves(B, ax); ex, ey = ev(pc, h, P, x, kinds), ev(pc, h, P, y, kinds); n[0] += 2; c.append(((min(ex[1], ey[1]) if min(ex[1], ey[1]) > 1e-6 else 0, v[ax]), ax, x, y, ex, ey))
        if not c: return False
        _, ax, x, y, ex, ey = max(c, key=lambda t: t[0]); out.append('n%d' % (ax + 1)); return rec(x, dep + 1, ex) and rec(y, dep + 1, ey)
    t = time.time(); ok = rec(N.FULL, 0, ev(pc, h, P, N.FULL, kinds)); b = ''
    if bad:
        B, g = bad[0]; b = 'box %s g %.3g' % (' '.join('%.6f' % (x / T) for x in B), g)
    return '\t'.join([nm, '1' if ok else '0', str(sum(how.values())), str(n[0]), ' '.join('%s:%d' % x for x in sorted(how.items())), ' '.join(out) if ok else '-', '%.1f' % (time.time() - t), b])
if __name__ == '__main__':
    ln, out, NP = sys.argv[1], sys.argv[2], int(sys.argv[3]); o = dict(x.split('=', 1) for x in sys.argv[4:]); seen = set(); J = []
    for l in (sys.stdin if ln == '-' else open(ln)):
        f = l.split(' ', 2)
        if f[1] == 'S' and f[0] not in seen: seen.add(f[0]); J.append((l, int(o.get('NMAX', 60000)), int(o.get('DMAX', 45)), o.get('KINDS', 'fx')))
    J = J[int(o.get('FROM', 0)):int(o.get('TO', 10 ** 9))]; t0 = time.time(); n = k = b = 0
    with mp.get_context('fork').Pool(NP) as PO, open(out, 'w') as g:
        for r in PO.imap_unordered(one, J, 1):
            g.write(r + '\n'); g.flush(); f = r.split('\t', 4); n += 1; k += f[1] == '1'; b += int(f[2]) if f[1] == '1' else 0
    print('certificates', n, 'closed', k, 'leaves', b, 'sec %d' % (time.time() - t0))
