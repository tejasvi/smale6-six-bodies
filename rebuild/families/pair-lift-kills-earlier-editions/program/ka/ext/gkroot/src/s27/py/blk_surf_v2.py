#!/usr/bin/env python3
""
import json
import math
import os
import sys
import time

_argv = sys.argv
sys.argv = ['blk_point_v3.py', '/dev/null', '/dev/null']
sys.path.insert(0, '/pair-lift-kit/src/s27/py')
import blk_point_v3 as BP  # noqa: E402
sys.argv = _argv

mp = BP.mp
TASKS, PTS, OUT = sys.argv[1], sys.argv[2], sys.argv[3]
WORKER = int(sys.argv[4]) if len(sys.argv) > 4 else 0
NW = int(sys.argv[5]) if len(sys.argv) > 5 else 1
HLOW, S0 = (1 / 16) ** 3, math.sqrt(2 / 7)


class Binder:
    def __init__(self, row, txt=None):
        self.key, self.lift, self.src, self.abc, self.reason = row[:5]
        last, self.pc, self.h, rR, rI, X = BP.kit_block(self.src, self.abc, txt)
        self.XC = [(BP.coeffs(xr), BP.coeffs(xi)) for xr, xi in X]
        self.n = 0
        self.fms = []

    def full(self, x):
        self.n += 1
        envp = BP.env_at(self.pc, self.h, self.XC, [mp.mpf(v) for v in x])
        pq = BP.point_quant(BP.slots_at(self.lift, envp))
        self.fms.append(float(pq['fm']))
        return pq


def surface(B):
    c0 = B.full((0, 0, 0))
    sc = abs(c0['q'])
    best, bax = -1, 0
    for a in range(3):
        e = [0, 0, 0]
        e[a] = 1
        p = B.full(tuple(e))
        e[a] = -1
        m = B.full(tuple(e))
        d = abs(p['q'].imag - m['q'].imag)
        if d > best:
            best, bax = d, a
    oth = [a for a in range(3) if a != bax]
    grid = [-1, -0.5, 0, 0.5, 1]
    pts = []
    for u in grid:
        for v in grid:
            def X(t):
                x = [0.0, 0.0, 0.0]
                x[bax], x[oth[0]], x[oth[1]] = t, u, v
                return tuple(x)
            ts = [-1, -0.5, 0, 0.5, 1]
            vals = [B.full(X(t)) for t in ts]
            for i in range(4):
                fa, fb = vals[i]['q'].imag, vals[i + 1]['q'].imag
                if fa == 0:
                    pts.append(vals[i])
                    continue
                if fa * fb > 0:
                    continue
                a, b = ts[i], ts[i + 1]
                side = 0
                pm = None
                for _ in range(8):
                    t = (a * fb - b * fa) / (fb - fa)
                    pm = B.full(X(t))
                    fm = pm['q'].imag
                    if fm * fb > 0:
                        b, fb = t, fm
                        if side == -1:
                            fa /= 2
                        side = -1
                    else:
                        a, fa = t, fm
                        if side == 1:
                            fb /= 2
                        side = 1
                    if abs(fm) < 1e-12 * sc:
                        break
                pm['x'] = X(t)
                pts.append(pm)
    return pts, bax


def verdicts(pts):
    P = [p for p in pts if p['q'].real > 0]
    out = dict(n_surf=len(pts), n_pos=len(P))
    if not P:
        out.update(z1='nosurf', zn={}, hol_max=None, hlow=False, holz=False)
        return out
    hol = max(float(p['hol']) for p in P)
    sv = [p['V'].imag / abs(p['V']) for p in P]
    if hol <= 1 and (all(x > 0 for x in sv) or all(x < 0 for x in sv)):
        z1 = 'Z1'
    elif hol <= 1:
        z1 = 'Z1x'
    else:
        z1 = 'Z1h' if (all(x > 0 for x in sv) or all(x < 0 for x in sv)) else 'Z1hx'
    zn = {}
    for j in range(4, 12):
        for b in (0, 1):
            f = [p['eat'][(j, b)] for p in P]
            crit = [x for x in f if not (x[0] > 0 or x[1] < 0)]
            if not crit:
                zn['%d%d' % (j, b)] = 'E12'
            elif all(x[2] > 0 for x in crit) or all(x[2] < 0 for x in crit):
                zn['%d%d' % (j, b)] = 'E3'
            else:
                zn['%d%d' % (j, b)] = 'X'
    rlo = min(float(p['r']) for p in P)
    rhi = max(float(p['r']) for p in P)
    slo = math.sqrt(rlo)
    out.update(z1=z1, zn=zn, hol_max=hol, hol_min=min(float(p['hol']) for p in P), rK=[rlo, rhi],
               hlow=(rlo >= 1 / 19 and rhi <= 19 and hol <= HLOW), holz=(slo >= S0 and hol <= 1),
               n_zn_ok=sum(1 for j in range(4, 12) if all(zn['%d%d' % (j, b)] != 'X' for b in (0, 1))),
               n_zn_ok_b0=sum(1 for j in range(4, 12) if zn['%d0' % j] != 'X'))
    return out


def main():
    rows = {r[0]: r for r in (ln.rstrip('\n').split('\t') for ln in open(TASKS)) if r and r[0] != 'key'}
    todo = []
    for ln in open(PTS):
        d = json.loads(ln)
        if 'error' in d or d['mu'] != 0 or d['mu_re']:
            continue
        if d['key'] in rows and (os.environ.get('SURF_ONLY_SAMPLE') != '1' or d['reason'] != 'p2es446'):
            todo.append(rows[d['key']])
    todo = [r for i, r in enumerate(todo) if i % NW == WORKER]
    done = set()
    if os.path.exists(OUT):
        for ln in open(OUT):
            try:
                done.add(json.loads(ln)['key'])
            except Exception:  # noqa: BLE001
                pass
    with open(OUT, 'a') as fo:
        for r in todo:
            if r[0] in done:
                continue
            t0 = time.time()
            try:
                B = Binder(r)
                pts, bax = surface(B)
                v = verdicts(pts)
                offm = all(x > 0 for x in B.fms) or all(x < 0 for x in B.fms)
                if v.get('zn'):
                    v['n_zn_ok_offm'] = sum(1 for j in range(4, 12) if (v['zn']['%d0' % j] != 'X' and (offm or v['zn']['%d1' % j] != 'X')))
                d = dict(key=r[0], lift=r[1], reason=r[4], bax=bax, nevals=B.n, secs=round(time.time() - t0, 1), offm=offm,
                         fm_range=[min(B.fms), max(B.fms)], **v)
            except Exception as ex:  # noqa: BLE001
                d = dict(key=r[0], lift=r[1], reason=r[4], error=repr(ex)[:300])
            fo.write(json.dumps(d) + '\n')
            fo.flush()
            print(d['key'], d.get('z1'), d.get('n_zn_ok'), d.get('n_pos'), d.get('secs'), d.get('error', ''), flush=True)


if __name__ == '__main__':
    main()
