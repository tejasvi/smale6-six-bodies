






from twin_forms_v1 import M, MQ, W, XG, inv, rad


def cenf(F):
    g = F.x.g
    return M(MQ(F.x.e, XG.GQ(g.o, list(g.a), list(g.b), 0)))


def better(old, new):
    def tot(z):
        a, b = rad(z)
        return a + b
    return new if tot(new) < tot(old) else old


def sq_ref(S, w):
    c = cenf(w); h = inv(c + c); d = w - c
    return better(w, (S + c * c) * h - (d * d) * h)


def cu_ref(S, w):
    c = cenf(w); h = inv(W(3) * (c * c)); d = w - c
    return better(w, (c + (S - (c * c) * c) * h) - ((d * d) * (w + (c + c))) * h)


def refine(O, R, r2, r3, rounds=3, log=None):
    one = W(1); x2 = O[0] * O[0]; x3 = x2 * inv(R * R); a, o3, o4 = O[2], O[3], O[4]; v5 = O[5] * inv(a); d = inv(O[1])
    ix2, ix3 = inv(x2), inv(x3); A2, A3 = r2 * x2, r3 * x3
    for n in range(rounds):
        e = d * d; a2 = a * a; x3a2 = x3 * a2
        o3 = sq_ref(x2 * inv((one - x2) * (x2 * e - one)), o3)
        o4 = sq_ref(x2 * inv((x2 - x3) * (one - x2 * inv(x3a2))), o4)
        v5 = sq_ref(x3 * inv((one - x3) * (x3a2 * e - one)), v5)
        k3, k4, k5 = (o3 * o3) * o3, (o4 * o4) * o4, (v5 * v5) * v5
        A = (x2 * k5) * (ix3 - x3a2 * e); B = (x3 * k3) * (ix2 - x2 * e) - k4 * (x3 * ix2); C = k4 * (x2 * ix3)
        c = cenf(a); dl = a - c; c2 = c * c; f = (A * (c2 * c) - B * c2) - C; f1 = (W(3) * (A * c2)) - (W(2) * (B * c))
        a = better(a, c - (f + (dl * dl) * (A * (a + (c + c)) - B)) * inv(f1))
        d = cu_ref(-(inv(A2 + A3 * ((a * a) * a))), d)
        if log is not None:
            log.append(' '.join('%s %.1e' % (k, rad(z)[0]) for k, z in (('a', a), ('o3', o3), ('o4', o4), ('v5', v5), ('d25', d))))
    return [O[0], inv(d), a, o3, o4, v5 * a]
