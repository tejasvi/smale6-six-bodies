#!/usr/bin/env python3
"""ex_tree_v1.py LINES OUT NP [NMAX=60000] [DMAX=45] [MODE=best|width] (input 3, hD): trees of boxes for the test RTKE.numEX (exact mass not real, or the size test) in the exact integer twin; at every cut the axis whose worse half has the larger |Im m| / spread (MODE best), else the wider one.
OUT: name TAB closed TAB leaves TAB evaluations TAB leaves by kind TAB tree (n1 n2 n3 | i a)"""
import sys, os, collections, multiprocessing as mp, time
sys.dont_write_bytecode = True; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import klf as K, numr_v1 as N
T = 1 << 64; mul, add, sub, inv, neg, ONE = K.mul, K.add, K.sub, K.inv, K.neg, K.ONE
def imE(r, R, a, e, s, p, q, z):
    """RTKE.imE, same order of operations: |Im m| / spread (closed when > 1)"""
    A2 = mul(a, a); y = inv(A2); f = inv(e); f2 = mul(f, f); f3 = mul(f2, f); D3 = sub(ONE, f3); iD = inv(D3); NN = add(A2, r); s2 = mul(s, s); RR = mul(R, R); NR = sub(mul(mul(NN, NN), mul(s2, f2)), RR); iN = inv(NR)
    v = mul(mul(s, q), f); dq = sub(mul(mul(v, v), v), mul(mul(p, p), p)); Ny = mul(NN, y); Dl = sub(mul(mul(Ny, Ny), s2), RR); Ph = sub(add(add(ONE, R), mul(r, y)), mul(mul(add(NN, R), Dl), iN)); m = mul(mul(dq, iD), Ph)
    return abs(m[0][1]), K.sim(m)
def ev(pc, h, P, B):
    F = K.mons(B); r = K.parLF(1, pc[0], h[0], B[0], B[1]); R = add(ONE, mul(r, K.parLF(2, pc[1], h[1], B[2], B[3]))); u = [K.cplf(x, F) for x in P]; g = 0.0
    try:
        i, s = imE(r, R, *u); g = i / (s + 1.)
        if s < i: return 'i', g, u
    except (K.Fail, ZeroDivisionError): pass
    try:
        if N.numAG(r, R, *u): return 'a', 9.0, u
    except (K.Fail, ZeroDivisionError): pass
    return None, g, u
def one(a):
    l, NMAX, DMAX, best = a; nm, sd, cls, nu, pc, h, P = N.parse(l); n = [0]; how = collections.Counter(); out = []; sys.setrecursionlimit(10000)
    def rec(B, dep, E):
        w, g, u = E
        if w: how[w] += 1; out.append(w); return True
        if dep >= DMAX or n[0] > NMAX: return False
        v = [sum(K.nU(f[1 + a]) / (K.nU(f[0]) + 1.) for f in u) for a in range(3)]
        if best:
            c = []
            for ax in range(3):
                if B[2 * ax + 1] & 1: continue
                x, y = K.halves(B, ax); ex, ey = ev(pc, h, P, x), ev(pc, h, P, y); n[0] += 2; c.append(((min(ex[1], ey[1]) if min(ex[1], ey[1]) > 1e-6 else 0, v[ax]), ax, x, y, ex, ey))
            if not c: return False
            _, ax, x, y, ex, ey = max(c, key=lambda t: t[0])
        else:
            ax = max(range(3), key=lambda i: v[i]); x, y = K.halves(B, ax); ex, ey = ev(pc, h, P, x), ev(pc, h, P, y); n[0] += 2
        out.append('n%d' % (ax + 1)); return rec(x, dep + 1, ex) and rec(y, dep + 1, ey)
    ok = rec(N.FULL, 0, ev(pc, h, P, N.FULL)); return '\t'.join([nm, '1' if ok else '0', str(sum(how.values())), str(n[0]), ' '.join('%s:%d' % x for x in sorted(how.items())), ' '.join(out) if ok else '-'])
if __name__ == '__main__':
    ln, out, NP = sys.argv[1], sys.argv[2], int(sys.argv[3]); o = dict(x.split('=', 1) for x in sys.argv[4:]); seen = set(); J = []
    for l in open(ln):
        f = l.split(' ', 2)
        if f[1] == 'S' and f[0] not in seen: seen.add(f[0]); J.append((l, int(o.get('NMAX', 60000)), int(o.get('DMAX', 45)), o.get('MODE', 'best') == 'best'))
    t0 = time.time(); n = k = b = 0
    with mp.get_context('fork').Pool(NP) as PO, open(out, 'w') as g:
        for r in PO.imap_unordered(one, J): g.write(r + '\n'); g.flush(); n += 1; f = r.split('\t', 3); k += f[1] == '1'; b += int(f[2]) if f[1] == '1' else 0
    print('certificates', n, 'closed', k, 'leaves', b, 'sec %.0f' % (time.time() - t0))
