#!/usr/bin/env python3
"""pol_tree_v1.py LINES OUT NP [NMAX=20000] [DMAX=60] [NAMES=file] (input 3, hD): trees of boxes for plain single certificates (FLW494.certSetS), exact integer twin of MF2P.numPL = imP || RTKE.numEX.
imP: the mass by its definition m (1 - f^3) = (1 + R + r/a^2) v^3 + (a^2 - 1)(1 + r/a^2) p^3 - (N + R) Z^3 (f = 1/e, sg = s f, v = sg q, Z = s z, N = a^2 + r), where the one large term Z^3 is known as well as a, r, R:
  sg^3 = (r + a^2 f^3) / N (first row), Z^2 = R N sg^2 / ((R + N)(N sg^2 + R)) (fourth row), each by two Newton steps x = c + (x^2 - c^2) / (x + c) from the enclosures s f and s z.
For |e| from some hundred on the certificate's own error radii (3e-4 of e, s, p, q, z) no longer enter. OUT: name, closed, leaves, evaluations, leaves by kind (p i a), tree (n1 n2 n3 | leaf)"""
import sys, os, collections, multiprocessing as mp, time
sys.dont_write_bytecode = True; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import klf as K, numr_v1 as N
T = 1 << 64; mul, add, sub, inv, neg, ONE = K.mul, K.add, K.sub, K.inv, K.neg, K.ONE
def con(z): return (z[0], K.Z, K.Z, K.Z, K.Z, 0)          # the constant "centre of z"
def rtS(q, x): c = con(x); d = add(x, c); return add(c, mul(sub(q, mul(c, c)), inv(d)))                                      # x^2 = q, x + c != 0
def rtC(q, x): c = con(x); d = add(add(mul(x, x), mul(x, c)), mul(c, c)); return add(c, mul(sub(q, mul(mul(c, c), c)), inv(d)))      # x^3 = q
def imP(r, R, a, e, s, p, q, z):
    """MF2P.imP, same order of operations: |Im m|, spread (closed when |Im m| > spread)"""
    A2 = mul(a, a); y = inv(A2); f = inv(e); f3 = mul(mul(f, f), f); D3 = sub(ONE, f3); iD = inv(D3); NN = add(A2, r); iN = inv(NN); sf = mul(s, f); cu = mul(add(r, mul(A2, f3)), iN)
    sg = rtC(cu, rtC(cu, sf)); Ns = mul(NN, mul(sg, sg)); RN = add(R, NN); dz = mul(RN, add(Ns, R)); zq = mul(mul(R, Ns), inv(dz)); Z = rtS(zq, rtS(zq, mul(s, z)))
    O1 = add(ONE, mul(r, y)); v = mul(sg, q)
    M = sub(add(mul(add(O1, R), mul(mul(v, v), v)), mul(mul(sub(A2, ONE), mul(mul(p, p), p)), O1)), mul(RN, mul(mul(Z, Z), Z))); m = mul(M, iD)
    return abs(m[0][1]), K.sim(m)
def imE(r, R, a, e, s, p, q, z):
    A2 = mul(a, a); y = inv(A2); f = inv(e); f2 = mul(f, f); f3 = mul(f2, f); D3 = sub(ONE, f3); iD = inv(D3); NN = add(A2, r); s2 = mul(s, s); RR = mul(R, R); NR = sub(mul(mul(NN, NN), mul(s2, f2)), RR); iN = inv(NR)
    v = mul(mul(s, q), f); dq = sub(mul(mul(v, v), v), mul(mul(p, p), p)); Ny = mul(NN, y); Dl = sub(mul(mul(Ny, Ny), s2), RR); Ph = sub(add(add(ONE, R), mul(r, y)), mul(mul(add(NN, R), Dl), iN)); m = mul(mul(dq, iD), Ph)
    return abs(m[0][1]), K.sim(m)
def ev(pc, h, P, B):
    F = K.mons(B); r = K.parLF(1, pc[0], h[0], B[0], B[1]); R = add(ONE, mul(r, K.parLF(2, pc[1], h[1], B[2], B[3]))); u = [K.cplf(x, F) for x in P]; g = 0.0
    try:
        i, s = imP(r, R, *u); g = i / (s + 1.)
        if s < i: return 'p', g, u
    except (K.Fail, ZeroDivisionError): pass
    try:
        i, s = imE(r, R, *u); g = max(g, i / (s + 1.))
        if s < i: return 'i', g, u
    except (K.Fail, ZeroDivisionError): pass
    try:
        if N.numAG(r, R, *u): return 'a', 9.0, u
    except (K.Fail, ZeroDivisionError): pass
    return None, g, u
def one(a):
    l, NMAX, DMAX = a; nm, sd, cls, nu, pc, h, P = N.parse(l); n = [0]; how = collections.Counter(); out = []; sys.setrecursionlimit(10000)
    def rec(B, dep, E):
        w, g, u = E
        if w: how[w] += 1; out.append(w); return True
        if dep >= DMAX or n[0] > NMAX: return False
        v = [sum(K.nU(f[1 + a]) / (K.nU(f[0]) + 1.) for f in u) for a in range(3)]; c = []
        for ax in range(3):
            if B[2 * ax + 1] & 1: continue
            x, y = K.halves(B, ax); ex, ey = ev(pc, h, P, x), ev(pc, h, P, y); n[0] += 2; c.append(((min(ex[1], ey[1]) if min(ex[1], ey[1]) > 1e-6 else 0, v[ax]), ax, x, y, ex, ey))
        if not c: return False
        _, ax, x, y, ex, ey = max(c, key=lambda t: t[0]); out.append('n%d' % (ax + 1)); return rec(x, dep + 1, ex) and rec(y, dep + 1, ey)
    ok = rec(N.FULL, 0, ev(pc, h, P, N.FULL)); return '\t'.join([nm, '1' if ok else '0', str(sum(how.values())), str(n[0]), ' '.join('%s:%d' % x for x in sorted(how.items())), ' '.join(out) if ok else '-'])
if __name__ == '__main__':
    ln, out, NP = sys.argv[1], sys.argv[2], int(sys.argv[3]); o = dict(x.split('=', 1) for x in sys.argv[4:]); seen = set(); J = []; W = {x.split()[0] for x in open(o['NAMES'])} if 'NAMES' in o else None
    for l in open(ln):
        f = l.split(' ', 2)
        if f[1] == 'S' and f[0] not in seen and (W is None or f[0] in W): seen.add(f[0]); J.append((l, int(o.get('NMAX', 20000)), int(o.get('DMAX', 60))))
    t0 = time.time(); n = k = b = 0
    with mp.get_context('fork').Pool(NP) as PO, open(out, 'w') as g:
        for r in PO.imap_unordered(one, J): g.write(r + '\n'); g.flush(); n += 1; f = r.split('\t', 3); k += f[1] == '1'; b += int(f[2]) if f[1] == '1' else 0
    print('certificates', n, 'closed', k, 'leaves', b, 'sec %.0f' % (time.time() - t0))
