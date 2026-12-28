CHECK = [3]
_C = {}

def _lay(ly, POS):
    k = (ly.s, ly.NKpos, len(POS))
    q = _C.get(k)
    if q is None:
        assert ly.s % 8 == 0
        nb, n, half = ly.s // 8, ly.NKpos + 1, 1 << (ly.s - 1)
        mono = set(POS)
        no = b''.join(b'\x00' * nb if p in mono else b'\xff' * nb for p in range(n))
        q = _C[k] = (nb, n, half, int.from_bytes(half.to_bytes(nb, 'little') * n, 'little'), int.from_bytes(no, 'little'), [(nb * p, nb * p + nb) for p in POS])
    return q

def enc(ly, POS, CUM, P):

    if P == 0:
        return 0, 0
    nb, n, half, bias, NO, SL = _lay(ly, POS)
    Q = P + bias
    assert Q >= 0 and Q >> (ly.s * n) == 0, 'digits above the layout'
    assert not (Q ^ bias) & NO, 'digit outside the monomial slots'
    qb = Q.to_bytes(nb * n, 'little')
    fb = int.from_bytes
    dg = [(r, c) for r, c in enumerate([fb(qb[a:b], 'little') - half for a, b in SL]) if c]
    m = 1 + max(r for r, _ in dg)
    m = next(c for c in CUM if c >= m)
    e, l1, V = 1 << 30, 0, [0] * m
    for r, c in dg:
        z = (c & -c).bit_length() - 1
        if z < e:
            e = z
    e = min(e, 255)
    top = 0
    for r, c in dg:
        a = abs(c)
        l1 += a
        a >>= e
        if a > top:
            top = a
        V[r] = (a << 1) | (1 if c < 0 and a else 0)
    w = top.bit_length() + 1
    assert w < 256 and m < 1024
    x = 0
    for v in reversed(V):
        x = (x << w) | v
    return (((x << 10) | m) << 16) | (w << 8) | e, l1

def make(V2, PK):

    p0, c0 = V2.enc_pairs_gated, V2.enc_cms_gated

    def pairs_l1(ly, POS, CUM, pairs):
        X, L = [], []
        for p in pairs:
            a, la = enc(ly, POS, CUM, p[0])
            b, lb = enc(ly, POS, CUM, p[1])
            X += [a, b]
            L.append(la + lb)
        if CHECK[0] > 0:
            CHECK[0] -= 1
            assert X == p0(ly, POS, CUM, pairs), 'fast packing differs (pairs)'
        return X, L

    def enc_pairs_gated(ly, POS, CUM, pairs):
        if ly.s % 8:
            return p0(ly, POS, CUM, pairs)
        return pairs_l1(ly, POS, CUM, pairs)[0]

    def enc_cms_gated(ly, POS, CUM, ms):
        if ly.s % 8:
            return c0(ly, POS, CUM, ms)
        X = []
        for m in ms:
            X += [enc(ly, POS, CUM, m[0])[0], enc(ly, POS, CUM, m[1])[0], m[2], m[3]]
        if CHECK[0] > 0:
            CHECK[0] -= 1
            assert X == c0(ly, POS, CUM, ms), 'fast packing differs (models)'
        return X
    return pairs_l1, enc_pairs_gated, enc_cms_gated

def norms(l_, prog, f, pins, best):

    res, sc, nk = [], l_.SC, 2 * l_.NK + 2
    for q in prog:
        o = q[0]
        if o == 'mul':
            x, y = res[-q[1]], res[-q[2]]
            b = (x + 1) * (y + 1)
            if b > best:
                best = b
            v = (x * y >> sc) + nk
        elif o == 'fv':
            v = f[q[1]]
        elif o == 'pv':
            v = pins[q[1]]
        elif o == 'cst':
            v = abs(q[1]) + abs(q[2])
        elif o == 'add' or o == 'sub':
            v = res[-q[1]] + res[-q[2]]
        elif o == 'neg':
            v = res[-q[1]]
        elif o == 'smul':
            v = abs(q[1]) * res[-q[2]]
        else:
            return None, best
        res.append(v)
    return res, best

def quick_wmax(sm, c, t):

    ly, cen, Y = c['ly'], t['l1c'], t['l1y']
    pin = [int(p[2]) for p in c['PINS']]
    rj, best = norms(ly, sm.Jprog, cen, pin, 0)
    rf, best = norms(c['H']['ly'], sm.Fprog, cen, [int(p[2]) for p in c['H']['PINSH']], best) if t.get('sharp') else norms(ly, sm.Fprog, cen, pin, best)
    if rj is None or rf is None:
        return None
    n = len(t['Ym'][0])
    for z in range(0, len(Y), n):
        for m, jr, k_ in zip(Y[z:z + n], sm.Jo, sm.Fo):
            best = max(best, (m + 1) * (rf[k_] + 1), *((m + 1) * (rj[jr[j]] + 1) for j in range(5)))
    return best
