import math
import plib_v1 as PB
import two_v1 as TW
import pkl_rec_v1 as PR
import split_fast_v1 as SF
S = 64
ONE = 1 << S

def data(C):
    P = [PB.poly(C, l) for l in range(12)]
    n = lambda l, p: TW.nest(P[l][p])
    r = lambda l, p: C['rinN'][l + 12 * p]
    v = {}
    for j in range(2, 6):
        v[j] = (P[5 + j][0], P[5 + j][1], r(5 + j, 0), r(5 + j, 1), TW.bnd(3, n(5 + j, 0)) + r(5 + j, 0), TW.bnd(3, n(5 + j, 1)) + r(5 + j, 1))
    v[6] = ({(0, 0, 0): ONE}, {}, 0, 0, ONE, 0)
    D0 = (P[11][0].get((0, 0, 0), 0), P[11][1].get((0, 0, 0), 0))
    sub0 = lambda q, c: TW.add(3, q, [[[-c]]])
    e = (TW.bnd(3, sub0(n(11, 0), D0[0])) + r(11, 0), TW.bnd(3, sub0(n(11, 1), D0[1])) + r(11, 1))
    bR, bI = (TW.bnd(3, n(11, 0)) + r(11, 0), TW.bnd(3, n(11, 1)) + r(11, 1))
    return (P, v, D0, e, bR * bR + bI * bI << 128)

def excl(D0, e, a, b, s):
    er = 2 * s * (abs(a) + abs(b)) + 2 * s * s
    return (e[0] << S) + er < abs(a * a - b * b - (D0[0] << S)) or (e[1] << S) + er < abs(2 * a * b - (D0[1] << S))

def tube7(C, P, v, a, b, s):
    ms, wd = (PB.monos(C['DC']), C['wd'])
    st, rin = ([], [0] * 14)
    rd = lambda x: x + (1 << S - 1) >> S
    for j in range(7):
        if j < 2:
            st.append(C['cen_st'][j])
            rin[j], rin[7 + j] = (C['rinN'][j], C['rinN'][12 + j])
            continue
        vR, vI, r0, r1, BR, BI = v[j]
        w, dR, dI = ([], 0, 0)
        for m in ms:
            x = (P[j][0].get(m, 0) << S) + a * vR.get(m, 0) - b * vI.get(m, 0)
            y = (P[j][1].get(m, 0) << S) + a * vI.get(m, 0) + b * vR.get(m, 0)
            X, Y = (rd(x), rd(y))
            dR += abs(x - (X << S))
            dI += abs(y - (Y << S))
            w.append((X, Y))
        c = lambda z: -(-z >> S)
        rin[j] = C['rinN'][j] + c(dR + abs(a) * r0 + abs(b) * r1 + s * (BR + BI))
        rin[7 + j] = C['rinN'][12 + j] + c(dI + abs(a) * r1 + abs(b) * r0 + s * (BR + BI))
        st.append([[PB.enc([x for x, _ in w], wd), PB.enc([y for _, y in w], wd)]])
    return dict(DC=C['DC'], wd=wd, N=7, pcs=C['pcs'], cen_st=st, rinN=rin, LR=C['LR'], LM=C['LM'], DY=C['DY'])

def tubes(C, KL, cap=8, depth=6, most=200, rmax=0.3):
    import os
    depth, most = (int(os.environ.get('TUBE_DEPTH', depth)), int(os.environ.get('TUBE_MOST', most)))
    P, v, D0, e, x = data(C)
    hm = math.isqrt(math.isqrt(x)) + 1
    s0 = 1 << hm.bit_length()
    q = 1 << max(hm.bit_length() - 4, 8)
    s0 = -(-hm // q) * q
    T, bad = ([], [])
    away = lambda q: q[0] > 0 or q[1] < 0 or q[2] > 0 or (q[3] < 0)

    def go(a, b, s, d):
        if excl(D0, e, a, b, s):
            return ['out']
        if len(T) > most or bad:
            bad.append('more than %d tubes' % most)
            return ['out']
        C7 = tube7(C, P, v, a, b, s)
        if max(C7['rinN']) / 2.0 ** S <= rmax:
            DC, p, h, U = PR.cert_record(C7)
            R = PR.rects(DC)
            k = SF.best(DC, KL, cap=cap) if away(R[2]) and away(R[3]) else None
            if k is not None:
                T.append(dict(a=a, b=b, s=s, C7=C7, DC=DC, P=p, h=h, U=U, kill=k[0], tree=k[1], parts=int(k[2]), worst=float(k[3]), rect=R))
                return ['tube', len(T) - 1]
        if d >= depth or s % 2:
            bad.append('depth')
            return ['out']
        g = s // 2
        return ['cut'] + [go(a + i * g, b + j * g, g, d + 1) for i in (-1, 1) for j in (-1, 1)]
    t = go(0, 0, s0, 0)
    return (None, bad[0]) if bad else (dict(s0=s0, D0=D0, tree=t, tubes=T), None)
