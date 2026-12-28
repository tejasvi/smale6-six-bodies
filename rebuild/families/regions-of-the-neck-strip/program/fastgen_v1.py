import math
from fractions import Fraction as Fr
_H, _C = {}, {}

def _half(s, n):

    k = (s, n)
    if k not in _H:
        hb = (1 << (s - 1)).to_bytes(s // 8, 'little')
        _H[k] = (int.from_bytes(hb * n, 'little'), hb)
    return _H[k]

def _digits(s, n, x):
    H, hb = _half(s, n)
    y = x + H
    w = s // 8
    if y < 0 or y >> (s * n):
        return None
    b, h, out = y.to_bytes(w * n, 'little'), 1 << (s - 1), {}
    for i in range(n):
        t = b[i * w:i * w + w]
        if t != hb:
            out[i] = int.from_bytes(t, 'little') - h
    return out

def make(LN, RB2, CU):
    old_coeffs, old_digits, old_dec = LN.coeffs, RB2.digits_of, None

    def coeffs(ly, x):
        if ly.s % 8:
            return old_coeffs(ly, x)
        k = (ly.s, ly.d, x)
        if k in _C:
            return dict(_C[k])
        o = _digits(ly.s, (2 * ly.d + 1) ** 3, x)
        assert o is not None, 'coefficient overflow'
        if len(_C) > 400:
            _C.clear()
        _C[k] = o
        return dict(o)

    def digits_of(ly, x):
        if ly.s % 8:
            return old_digits(ly, x)
        return _digits(ly.s, x.bit_length() // ly.s + 2, x) if x else {}

    def dec_comp4(ly, kept, x):
        w, k, g = x % 256, (x >> 8) % 256, (x >> 16) % 256
        n, rest = RB2.natR_dec(x >> 24)
        s = ly.s
        js, p, L = kept, 0, len(kept)
        off, mg, mw, sh = 1 << (w - 1) if w else 0, (1 << g) - 1, (1 << w) - 1, g + w
        acc = {}
        for _ in range(n):
            gap = rest & mg
            if gap >= 1:
                p += gap - 1
            j = js[p] if p < L else 0
            acc[j] = acc.get(j, 0) + ((rest >> g) & mw) - off
            p += 1
            rest >>= sh
        if not acc:
            return 0
        if s % 8 or any(not -(1 << (s - 1)) <= v < (1 << (s - 1)) for v in acc.values()):
            return sum(v << (s * j) for j, v in acc.items()) * (1 << k)
        m, wb, h = max(acc) + 1, s // 8, 1 << (s - 1)
        H, hb = _half(s, m)
        a = [hb] * m
        for j, v in acc.items():
            a[j] = (v + h).to_bytes(wb, 'little')
        return (int.from_bytes(b''.join(a), 'little') - H) << k

    def compose_disc(ly, pair, cl, hl, cc, hc):

        D, d = 2 * ly.d + 1, 2 * ly.d
        d = max([0] + [max(i % D, (i // D) % D, i // (D * D)) for pt in range(2) for i in coeffs(ly, pair[pt])])
        M = []
        for i in range(3):
            S, T, H = cc[i] - cl[i], hc[i], hl[i]
            Sp, Tp, Hp = [1], [1], [1]
            for _ in range(d):
                Sp.append(Sp[-1] * S); Tp.append(Tp[-1] * T); Hp.append(Hp[-1] * H)
            M.append([[math.comb(n, k) * Sp[n - k] * Tp[k] * Hp[d - n] for k in range(n + 1)] for n in range(d + 1)])
        HH = (hl[0] * hl[1] * hl[2]) ** d
        c0, l1, c = [0, 0], 0, [0, 0]
        for pt in range(2):
            P = {(i % D, (i // D) % D, i // (D * D)): a for i, a in coeffs(ly, pair[pt]).items()}
            for ax in range(3):
                Q = {}
                for e, a in P.items():
                    row = M[ax][e[ax]]
                    for k in range(e[ax] + 1):
                        f = e[:ax] + (k,) + e[ax + 1:]
                        Q[f] = Q.get(f, 0) + a * row[k]
                P = Q
            c0[pt] = P.get((0, 0, 0), 0)
            c[pt] = round(Fr(c0[pt], HH))
            l1 += abs(c0[pt] - c[pt] * HH) + sum(abs(v) for e, v in P.items() if e != (0, 0, 0))
        return (c[0], c[1]), -(-l1 // HH) + 2
    return coeffs, digits_of, dec_comp4, compose_disc

def install(LN, RB2, RB4, CU):
    co, di, de, cd = make(LN, RB2, CU)
    LN.coeffs, RB2.digits_of, RB4.dec_comp4, CU.compose_disc = co, di, de, cd

def selftest(B, LN, RB2, RB4, CU, rounds=6):
    import random
    rnd = random.Random(5)
    co, di, de, cd = make(LN, RB2, CU)
    oc, od, oe, ocd = LN.coeffs, RB2.digits_of, RB4.dec_comp4, CU.compose_disc
    for (dg, s) in ((9, 256), (8, 184)):
        ly = B.Lay(3, dg, 96 if s == 256 else 60, s)
        kept = RB2.kept_of(ly)
        for r in range(rounds):
            def poly(amp, dens):
                return LN.from_coeffs(ly, {j: rnd.randint(-(1 << amp), 1 << amp) for j in kept if rnd.random() < dens})
            x = poly(rnd.choice([3, 60, 97, s - 20]), rnd.choice([.05, .6, 1.0]))
            assert co(ly, x) == oc(ly, x), 'coeffs'
            assert di(ly, x) == od(ly, x), 'digits_of'
            y = RB4.enc_comp4(ly, kept, poly(rnd.choice([5, 60, 97]), rnd.choice([.05, .7, 1.0])))
            assert de(ly, kept, y) == oe(ly, kept, y), 'dec_comp4'
            if r < 3:
                pr = (poly(97, .8), poly(97, .8)); hl = [rnd.randrange(1, 1 << 95) for _ in range(3)]
                cl = [rnd.randrange(-(1 << 95), 1 << 95) for _ in range(3)]; hc = [max(1, h // rnd.randrange(1, 9)) for h in hl]; cc = [a + rnd.randrange(-(h // 2) - 1, h // 2 + 1) for a, h in zip(cl, hl)]
                assert cd(ly, pr, cl, hl, cc, hc) == ocd(ly, pr, cl, hl, cc, hc), 'compose_disc'
    return True
