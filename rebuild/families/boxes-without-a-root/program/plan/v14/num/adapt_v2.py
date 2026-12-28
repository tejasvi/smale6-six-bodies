from adapt_v1 import *
import adapt_v1 as A1
import time
def fcost(t): return t[4] if t[0] == 'leaf' else (.3 + sum(fcost(q) for q in t[3]) if t[0] == 'quad' else 1 + sum(fcost(q) for q in t[4]))
def sqof(path):
    cx = cy = 0; h = P40
    for i in path: k = h // 2; sx, sy = ((-1, -1), (-1, 1), (1, -1), (1, 1))[i]; cx += sx * k; cy += sy * k; h = k
    return cx, cy, h
def dcut(n, i):
    k = "D%d" % i
    if k not in n.kk:
        for v in list(n.kk.values()):
            if v[1].startswith("T.c%s " % "sat"[i]): n.kk[k] = v; break
    return n.cut(k, one(i))
class Search2(A1.Search):
    DPM = 0; NEAR = 1.4
    end = 1e18
    def light(s, n, cx, cy, h):
        if time.time() > s.end and (n.id, cx, cy, h) not in s.lc: raise Stop("time")
        return A1.Search.light(s, n, cx, cy, h)
    def go(s, n, cx, cy, h, path, dep):
        key = (n.id, cx, cy, h)
        if key in s.memo: return s.memo[key]
        o = s.light(n, cx, cy, h); cL = o[1] if o else INF; best = (cL, ('leaf', n, path, *o)) if o else None
        if o and o[1] > 1: s.avg[0] += o[1]; s.avg[1] += 1
        if cL > s.p.CH:
            if dep > 60: raise Stop('depth')
            rho = h / max(n.ra * P40, 1); canq = h % 2 == 0 and h > 1 << 18; opt = []
            if o is None and canq and (not n.pre or rho > s.p.rtop): opt = [(0, 'q', None)]
            else:
                for i in range(3):
                    try: c = dcut(n, i)
                    except Stop: continue
                    opt.append((1 + sum(s.est(m, cx, cy, h) for m in c[2]), 'b', c))
                if canq and rho > .02: opt.append((.3 + sum(s.est(n, *q) for q in s.subs(cx, cy, h)), 'q', None))
                if o is None and n.pre and canq and rho > s.p.rq and not any(s.light(m, cx, cy, h) for q in opt if q[1] == 'b' for m in q[2][2]): opt = [q for q in opt if q[1] == 'q']
            opt.sort(key=lambda q: q[0])
            for j, (e, kd, c) in enumerate(opt):
                if j == 0:
                    if o is not None and e >= cL * s.p.G: break
                elif not (best and best[0] < s.DPM and e < s.NEAR * best[0]) or j > 1: break
                if kd == 'q': ch = [s.go(n, *q, path + [i], dep + 1) for i, q in enumerate(s.subs(cx, cy, h))]; t = ('quad', n, path, [q[1] for q in ch]); cc = .3 + sum(q[0] for q in ch)
                else: ch = [s.go(m, cx, cy, h, path, dep + 1) for m in c[2]]; t = ('cut', n, path, c, [q[1] for q in ch]); cc = 1 + sum(q[0] for q in ch)
                if best is None or cc < best[0]: best = (cc, t)
            if best is None: raise Stop('no way')
        s.memo[key] = best; return best
DROP = .8
def polish(t, S, cap=1500):
    c = fcost(t); r = None
    if c <= cap and c > 3:
        try: r = S.go(t[1], *sqof(t[2]), list(t[2]), 0)
        except Stop: r = None
    if t[0] == 'leaf': return r if r and r[0] < c else (c, t)
    if r and r[0] < DROP * c: return r
    ch = [polish(q, S, cap) for q in t[3 if t[0] == 'quad' else 4]]; w = (.3 if t[0] == 'quad' else 1) + sum(q[0] for q in ch)
    if r and r[0] <= w: return r
    return (w, ('quad', t[1], t[2], [q[1] for q in ch])) if t[0] == 'quad' else (w, ('cut', t[1], t[2], t[3], [q[1] for q in ch]))
SETS = (dict(al=.15),)
def polish_region(tree, rg, sets=None, cap=250, dpm=60, tl1=12.0, tl2=25.0):
    best = (fcost(tree), tree); calls = 0
    for q, c_, d_, t_ in (((sets or SETS)[0], 80, 0, tl1), ((sets or SETS)[0], cap, dpm, tl2)):
        S = Search2(0 if rg == "L" else 1, rg, Par(**q)); S.DPM = d_; S.end = time.time() + t_; best = polish(best[1], S, c_); calls += S.calls
    return best[0], best[1], calls
