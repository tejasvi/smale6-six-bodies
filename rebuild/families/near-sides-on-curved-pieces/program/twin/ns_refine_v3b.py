import sys
exec(open(__import__('near_home').TWIN + 'ns_direct_v2.py').read().split("\nif __name__ == '__main__':")[0])

def row2(X, L, S5, S4):
    ph, ya, yb, yd, ep = (L[n] for n in ('ph', 'ya', 'yb', 'yd', 'ep')); C2, c2, al2, Q2, v2, z3, C3 = X['C2'], X['c2'], X['al2'], X['Q2'], X['v2'], X['z3'], X['C3']; al3 = mul(al2, X['al'])
    ep2, e55, S52, S42 = mul(ep, ep), add(ep, S5), mul(S5, S5), mul(S4, S4); M_ = sub(Q2, mul(C2, mul(c2, al2))); m = mul(mul(v2, v2), mul(ph, ph)); Ya = mul(mul(z3, mul(C3, c2)), pr(ya, ya, ya))
    MS = mul(M_, S42); r4 = sub(mul(MS, sub(one, mul(C2, S52))), Q2); P44 = mul(mul(add(yd, S4), M_), sub(one, mul(C2, ep2))); P45 = mul(e55, mul(MS, C2))
    c2a = mul(c2, al2); d3 = mul(al3, mul(S42, S4)); a_, b_ = sub(mul(Ya, mul(C2, m)), mul(d3, Q2)), sub(mul(d3, c2a), mul(Ya, al2)); g = mul(mul(z3, sub(Q2, mul(C2, mul(c2, m)))), pr(yb, yb, yb))
    r5 = add(mul(S5, add(mul(a_, S52), b_)), g); P55 = add(mul(a_, add(add(ep2, mul(ep, S5)), S52)), b_); P54 = mul(mul(al3, add(add(mul(yd, yd), mul(yd, S4)), S42)), mul(ep, sub(c2a, mul(Q2, ep2))))
    return sub(mul(r4, P54), mul(r5, P44)), add(mul(P55, P44), mul(P45, P54))

def refine(pc, m, order=ORDER, verb=False):
    F = pc.member(m); L = {n: F[n].x.g for n in NM}; S = fits(pc, m); st = []
    for k in order:
        X = ctx(pc, L['al']); t = 'ep' if k == 'e2' else k
        R, N = row2(X, L, S['ep'], S['yd']) if k == 'e2' else row(k, X, L, S[k]); l = XG.lQ(N)
        if l <= 0:
            if k == 'e2': continue
            return None, k
        q = XG.uQ(R) * D / l; r = -((-q.numerator) // q.denominator); g = gq(list(S[t].a), list(S[t].b), r)
        if verb: print('   ', k, 'radius %.2e -> %.2e' % (L[t].r / D, r / D))
        if r < L[t].r: L[t] = g; st.append((k, S[t], r))
    return dict(**{n: M(MQ((0, 0, 0), L[n])) for n in NM}), st
