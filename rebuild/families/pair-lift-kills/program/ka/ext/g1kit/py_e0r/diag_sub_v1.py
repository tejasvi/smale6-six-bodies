#!/usr/bin/env python3
""
import json
import math
import sys
import time
sys.path.insert(0, '/pair-lift-kit/src/s16/nopos')
sys.path.insert(0, '/pair-lift-kit/src/s38/py')
import pilot_hull_v1 as P  # noqa: E402
import restr_twin_v1 as RT  # noqa: E402


def parse_path(spec):
    return [(int(spec[i]), spec[i + 1] == 'H') for i in range(0, len(spec), 2)]


def cres_path(K, path, c):
    for a, hi in path:
        c = RT.cres(K, a, hi, c)
    return c


def load(ix):
    rows = open(P.TSV).read().splitlines()
    hdr = rows[0].split('\t')
    row = dict(zip(hdr, rows[1 + ix].split('\t')))
    for line in open(row['src_file']):
        d = json.loads(line)
        if d.get('id') == row['record_id']:
            return row, d
    raise KeyError(row['record_id'])


class Cert:
    def __init__(self, rec):
        self.pc, self.h = rec['box']['pc'], rec['box']['h']
        x0 = [tuple(v) for v in rec['seed']['x0']]
        y0 = [[tuple(v) for v in r] for r in rec['seed']['Y0']]
        self.rR, self.rI = rec['radii']['rR'], rec['radii']['rI']
        o = rec['orders']
        gR, gM, cdeg, ydeg = o['gR'], o['gM'], o['cdeg'], o['ydeg']
        Ks = P.kits(int(rec['kit']['W']))
        self.KR, self.KM, self.KC = Ks[gR], Ks[gM], Ks[cdeg]
        self.O = P.C.rops(self.KM)
        X, Y = P.C.newton(Ks, 5, 6, cdeg, ydeg, self.pc, self.h, x0, y0, P.rprog, P.rout)
        self.envK = P.E.envMof(self.KR, self.KM, 6, self.pc, self.h, self.rR, self.rI, P.E.xR(self.KR, self.KC, X))
        self.par = P.C.parEnv(self.KM, self.pc, self.h)

    def box(self, path):
        """sub-box (lo, hi) per axis 0..2 as floats"""
        c = [self.pc[t] / 2 ** 64 for t in range(3)]
        w = [abs(self.h[t]) / 2 ** 64 for t in range(3)]
        for a, hi in path:
            w[a] /= 2
            c[a] += w[a] if hi else -w[a]
        return [(c[t] - w[t], c[t] + w[t]) for t in range(3)]

    def front(self, path, lf, ks=2 ** 80):
        KM, O = self.KM, self.O
        envS = [cres_path(KM, path, c) for c in self.envK]
        regsP, flagP = P.KI.kvalues(KM, envS, P.PT.PLAINP_PROG)
        plain = [P.C.getD(envS, 5, P.T.czero)] + [P.C.tget(O, regsP, P.PT.PLAINP_OUT[k]) for k in range(5)]
        lifted = [P.T.cneg(x) if (lf and j in (3, 4, 5)) else x for j, x in enumerate(plain)]
        par3 = [cres_path(KM, path, c) for c in self.par[:3]]
        return par3 + lifted + [P.F.ccstD(KM, ks, 0, 80) for _ in range(3)], bool(flagP)

    def stage1(self, env):
        regs1, flag1 = P.KI.kvalues(self.KM, env, P.S1)
        env2 = [P.C.tget(self.O, regs1, r) for r in P.S1OUTS[:24]]
        return env2, bool(flag1)

    def lam_hull(self, env2):
        cr, ci, e, rr, ri = P.F.hull_data(self.KM, env2[13])
        S = self.KM.S
        return (cr / 2 ** e - rr / 2 ** S, cr / 2 ** e + rr / 2 ** S, ci / 2 ** e - ri / 2 ** S, ci / 2 ** e + ri / 2 ** S)

    def stage2(self, env2):
        regs2, flag2 = P.KI.kvalues(self.KM, env2, P.PROG2)
        lits = {k: P.lit_of(self.KM, regs2, P.MREG[k]) for k in P.LIT_SLOTS}
        return lits, bool(flag2)

    def jc(self, lits, path):
        b = self.box(path)
        s_lo = max(0, math.floor(b[2][0] * P.SC))
        s_hi = math.ceil(b[2][1] * P.SC)
        lam = lits[13]
        llo = math.floor((lam[0] / 2 ** lam[2] - lam[3] / 2 ** lam[5]) * P.SC)
        lhi = math.ceil((lam[0] / 2 ** lam[2] + lam[3] / 2 ** lam[5]) * P.SC)
        res = {}
        for nm, iBN, iBD, iZ, iY, iN, iN0, iAh, neg in P.BR:
            kB, kQ = P.kbits(lits[iBD]), P.kbits(lits[iZ])
            L = dict(BN=P.scaleLit(lits[iBN], kB), BD=P.scaleLit(lits[iBD], kB), M5=lits[54],
                     Ah=P.negLit(lits[iAh]) if neg else lits[iAh], Z=P.scaleLit(lits[iZ], kQ), Y=P.scaleLit(lits[iY], kQ),
                     N=P.scaleLit(lits[iN], kQ), N0=P.scaleLit(lits[iN0], kQ))
            ok, segs, info = P.cover3u(L, s_lo, s_hi, llo, lhi)
            res[nm] = (bool(ok), info.get('nseg'), info.get('why'))
        return res


def rel(r):
    v = abs(P.lval(r))
    return P.lrad(r) / v if v else float('inf')


if __name__ == '__main__':
    ix = int(sys.argv[1])
    specs = sys.argv[2:] or ['']
    row, rec = load(ix)
    t0 = time.time()
    ct = Cert(rec)
    print('rec', ix, row['record_id'], row['status'], 'touches_s0', row['touches_s0'], 'init %.1fs' % (time.time() - t0), flush=True)
    for spec in specs:
        path = parse_path(spec)
        for lf in (False, True):
            t1 = time.time()
            env, fP = ct.front(path, lf)
            env2, f1 = ct.stage1(env)
            lh = ct.lam_hull(env2)
            dead = lh[1] <= 0 or lh[2] > 0 or lh[3] < 0
            line = dict(path=spec or 'root', lift='B' if lf else 'A', box=[[round(x, 6) for x in b] for b in ct.box(path)],
                        flagP=fP, flag1=f1, lam=[float('%.4g' % x) for x in lh], lamDead=dead)
            if not dead:
                lits, f2 = ct.stage2(env2)
                line.update(flag2=f2, detM_rel=float('%.3g' % rel(lits[136])), M5_rel=float('%.3g' % rel(lits[54])),
                            Z0_rel=float('%.3g' % rel(lits[307])), BN0_rel=float('%.3g' % rel(lits[280])))
                if f2:
                    res = ct.jc(lits, path)
                    line['jc_pass'] = sum(v[0] for v in res.values())
                    line['jc_fail'] = {k: v for k, v in res.items() if not v[0]}
            line['sec'] = round(time.time() - t1, 1)
            print(json.dumps(line), flush=True)
