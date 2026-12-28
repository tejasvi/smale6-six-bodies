import light_ys8 as LY, joint_v2 as J2, joint_v3 as J3, joint_v4 as J4
from joint_v4 import *
INF = 1 << 60
class Par:
    def __init__(s, al=.3, bud=6000, CH=8, G=.97, rq=1.5, rtop=5.0, pen=2.5): s.al, s.bud, s.CH, s.G, s.rq, s.rtop, s.pen = al, bud, CH, G, rq, rtop, pen
def one(i): return lambda n: [1.0 if j == i else 0.0 for j in range(3)]
class Search:
    def __init__(s, which, rg, p): s.w, s.rg, s.p, s.lc, s.memo, s.calls, s.avg = which, rg, p, {}, {}, 0, [60.0, 1]
    def light(s, n, cx, cy, h):
        k = (n.id, cx, cy, h)
        if k not in s.lc:
            if not n.pre: s.lc[k] = None
            elif eout(0, P40, cx, cy, h): s.lc[k] = (Bits(1, 3), 1)
            else:
                s.calls += 1; o = LY.SRV[0].light(n, s.w, cx, cy, h, max(int(s.p.al * n.ra * P40), 1 << 14), s.p.bud)
                if (o is None or o[1] > LY.YC[0]) and h <= LY.YH[0] * P40:
                    try: c = LY.DH.dhdata(n.b.B if s.w == 0 else n.b.B2, n.mh if s.w == 0 else LY.DH.swapW(n.mh), cx, cy, h)
                    except (ZeroDivisionError, OverflowError, ValueError): c = None
                    if c is not None and not (c[1] and o is not None and o[1] <= LY.WCOST): o = (c[0], LY.YCOST, "Z") if c[1] == 0 else (c[0], LY.WCOST, "W")
                s.lc[k] = o
        return s.lc[k]
    def est(s, n, cx, cy, h):
        o = s.light(n, cx, cy, h); return o[1] if o else s.p.pen * s.avg[0] / s.avg[1]
    def subs(s, cx, cy, h): k = h // 2; return [(cx + sx * k, cy + sy * k, k) for sx, sy in ((-1, -1), (-1, 1), (1, -1), (1, 1))]
    def go(s, n, cx, cy, h, path, dep):
        key = (n.id, cx, cy, h)
        if key in s.memo: return s.memo[key]
        o = s.light(n, cx, cy, h); cL = o[1] if o else INF; best = (cL, ('leaf', n, path, *o)) if o else None
        if o and o[1] > 1: s.avg[0] += o[1]; s.avg[1] += 1
        if cL > s.p.CH:
            if dep > 60: raise Stop('depth at %s h %s' % ((cx / P40, cy / P40), h / P40))
            rho = h / max(n.ra * P40, 1); canq = h % 2 == 0 and h > 1 << 18; opt = []
            if o is None and canq and (not n.pre or rho > s.p.rtop): opt = [(0, 'q', None)]
            else:
                for i in range(3):
                    try: c = n.cut('D%d' % i, one(i))
                    except Stop: continue
                    if any(c[3][j] is not None for j in range(2)): opt.append((1 + sum(s.est(m, cx, cy, h) for m in c[2]), 'b', c))
                    else: opt.append((1, 'b', c))
                if canq and rho > .02: opt.append((.3 + sum(s.est(n, *q) for q in s.subs(cx, cy, h)), 'q', None))
                if o is None and n.pre:
                    if canq and rho > s.p.rq and not any(s.light(m, cx, cy, h) for q in opt if q[1] == 'b' for m in q[2][2]): opt = [q for q in opt if q[1] == 'q']
            opt.sort(key=lambda q: q[0])
            if opt and (o is None or opt[0][0] < cL * s.p.G):
                e, kd, c = opt[0]
                if kd == 'q': ch = [s.go(n, *q, path + [i], dep + 1) for i, q in enumerate(s.subs(cx, cy, h))]; t = ('quad', n, path, [q[1] for q in ch]); cc = sum(q[0] for q in ch)
                else: ch = [s.go(m, cx, cy, h, path, dep + 1) for m in c[2]]; t = ('cut', n, path, c, [q[1] for q in ch]); cc = 1 + sum(q[0] for q in ch)
                if cc < cL: best = (cc, t)
            elif best is None: raise Stop('no way at %s h %s' % ((cx / P40, cy / P40), h / P40))
        s.memo[key] = best; return best
def region(root, nm, p):
    S = Search(0 if nm == 'L' else 1, nm, p); c, t = S.go(root, 0, 0, P40, [], 0); return c, t, S
