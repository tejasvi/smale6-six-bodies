# pack_kernel_v1.py : pk2fast_v2.Kernel whose approximate inverse is rounded to short fields BEFORE the test (JR4K.BIG.PackV1.unpY): entry k = 20 a + 2 j + (0 re, 1 im), one shift per entry, WY bits per field (2 |v| + sign).
# The same Kernel object tiles and certifies; cert gets SH, NY, wd (stream width of the centre, multiple of 8)
import numpy as np, pk2fast_v2 as F
WY = 24
class PKernel(F.Kernel):
    wy = WY
    def pack(s, cen, Yd, pdy):
        L = 2 ** (s.wy - 1) - 1; s.sh = []
        for a in range(s.N):
            for j in range(s.N):
                for z in (0, 1):
                    d = Yd[a][j][z]; m = max([abs(v) for v in d.values()] or [0]); h = max(0, m.bit_length() - (s.wy - 1))
                    while m and ((m + (1 << h >> 1)) >> h) > L: h += 1
                    for t in list(d): v = d[t]; r = (abs(v) + ((1 << h) >> 1)) >> h; d[t] = (r << h) * (1 if v >= 0 else -1)
                    s.sh.append(h)
        s.Yd, s.cen = Yd, cen; return super().pack(cen, Yd, pdy)
    def cell(s, *a, **k):
        r = super().cell(*a, **k)
        if 'cert' in r:
            C = r['cert']; NY = SH = 0; fe = lambda v: 2 * abs(v) + (v < 0)
            for a in range(s.N):
                for j in range(s.N):
                    for z in (0, 1):
                        k_ = 20 * a + 2 * j + z; h = s.sh[k_]; assert h < 256; SH |= h << (8 * k_)
                        for i, t in enumerate(s.tsY):
                            v = s.Yd[a][j][z].get(t, 0); assert v % (1 << h) == 0; f = fe(v >> h) if v >= 0 else fe(-((-v) >> h)); assert f < 1 << s.wy; NY |= f << (s.wy * (20 * k_ + i))
            m = max(max((fe(v) for q in s.cen[l] [:2] for v in q.values()), default=0) for l in range(s.N)); m = max(m, max((fe(v) for row in s.Yd for e in row for q in e[:2] for v in q.values()), default=0)); wd = 8 * ((m.bit_length() + 8) // 8); enc = lambda q: sum(fe(q.get(t, 0)) << (wd * i) for i, t in enumerate(s.ts6))
            C['packed'] = dict(SH=SH, NY=NY, wd=wd, wy=s.wy, cen=[(enc(s.cen[l][0]), enc(s.cen[l][1])) for l in range(s.N)])
        return r
