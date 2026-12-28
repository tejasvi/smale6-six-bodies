"""Part 1: start values of the family H, from the cubic that the equations become at c = 0."""
import mpmath as mp
import old_chart as g1

mp.mp.dps = 60

def light_starts(a, et, A, B, singular):
    def mul(p, q):
        r = [mp.mpc(0)] * (len(p) + len(q) - 1)
        for i, x in enumerate(p):
            for j, y in enumerate(q): r[i + j] += x * y
        return r
    def sub(p, q):
        n = max(len(p), len(q)); p = p + [mp.mpc(0)] * (n - len(p)); q = q + [mp.mpc(0)] * (n - len(q))
        return [x - y for x, y in zip(p, q)]
    sq = mul([et, 1], [et, 1])
    q1 = sub([0, 0, 1], [a * a * v for v in sq]); q2 = sub([1], [a * a * v for v in sq])
    l1 = [(A + 1 - B) * et, 2]; l2 = [2 * A * et, (1 + A - B)]
    C = sub(mul(l1, q2), mul(l2, q1))
    while len(C) > 1 and abs(C[-1]) < mp.mpf(10) ** -40:
        C = C[:-1]
    rts = mp.polyroots(list(reversed(C)), maxsteps=300, extraprec=200)
    ev = lambda p, x: sum(cf * x ** i for i, cf in enumerate(p))
    out = []
    for t in rts:
        denom = ev(q1, t)
        if abs(denom) < mp.mpf(10) ** -30: continue
        L3 = -ev(l1, t) / denom
        L2 = t * L3; L1 = -L2 - et * L3; L0 = a * a * L1 ** 2 - L2 - A * et * L3
        if max(abs(L0), abs(L1), abs(L2), abs(L3)) > mp.mpf(10) ** -15:
            out.append([L0, L1, L2, L3])
    return out
