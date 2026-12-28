#!/usr/bin/env python3
"""ts_r5study_v1.py:
(ts_pilot_v1.stage1 env, Int-exact) on an F x F split with
  (a) the R4b PREFIX up to slot NPRE-1 (default 90: outputs a2, b5, b1, b2, b3, Y1, Y72..Y74, Ebk), and
  (b) the full R4b program,
and report pass counts, the first failing slot, and the output ball radii (relative) of the prefix outputs.
usage: ts_r5study_v1.py POLYC.jsonl LINE SIGMA CJ E1 E2 E3 FLIST(e.g. 1,2,4,8) [NPRE]"""
import json
import sys

import ts_pilot_v1 as TP  # noqa: E402

HM = TP.HM
T = TP.T
SC = TP.SC
PRE_OUT = [2, 66, 67, 68, 69, 74, 75, 76, 77, 89]


def env1(D, cell_c, cell_h, ks, huge=False):
    k = 2
    X = T.Ctx(k, list(cell_h))
    o = [cell_c[0] - D['pc'][0], cell_c[1] - D['pc'][1]]
    env = {}
    for t in range(2):
        env[t] = TP.par_slot(D['pc'][t] + o[t], t, k)
    for j in range(6):
        env[2 + j] = (TP.tshift2(TP.poly_tm(D['P'][j], D['rR'][j], k), o, D['h'], k),
                      TP.tshift2(TP.poly_tm(D['P'][6 + j], D['rI'][j], k), o, D['h'], k))
    for j in range(16):
        if j == 0:
            z = TP.cst_slot(TP.TCH, 0, TP.TCH, k)
        elif j == 1:
            z = TP.cst_slot(TP.NCH, 0, TP.NCH, k)
        elif j == 2:
            z = TP.cst_slot(0, 0, SC, k)
        elif j in (13, 14, 15):
            z = TP.cst_slot(ks[j - 13], 0, 0, k)
        else:
            z = TP.cst_slot(0, 0, 0, k)
        env[8 + j] = z
    if huge:

        E3 = env[3]
        Rr, Ri = HM.rcen(E3)
        if not HM.cdefMag(E3, Rr, Ri, X) < SC:
            return None, X
        inv = HM.crecip(E3, Rr, Ri, X)
        tmp = dict(env)
        tmp[999] = inv
        env[4] = HM.ceval(HM.M(HM.V(4), HM.V(999)), tmp, X)
        env[7] = HM.ceval(HM.M(HM.V(7), HM.V(999)), tmp, X)
        env[3] = inv
    return env, X


def cells(D, F):
    out = []
    for i0 in range(F):
        for i1 in range(F):
            ch = [D['h'][0] // F, D['h'][1] // F]
            cc = [D['pc'][0] - D['h'][0] + (2 * i0 + 1) * ch[0], D['pc'][1] - D['h'][1] + (2 * i1 + 1) * ch[1]]
            out.append((cc, ch))
    return out


def relrad(z, h):
    re, im = z
    r = TP.tball(re, h)[3] + TP.tball(im, h)[3]
    c = abs(re[0]) + abs(im[0])
    return r, c


def main():
    a = sys.argv[1:]
    path, line, sigma, cj = a[0], int(a[1]), int(a[2]), int(a[3])
    ks = (2 ** (80 - int(a[4])), 2 ** (80 - int(a[5])), 2 ** (80 - int(a[6])))
    flist = [int(x) for x in a[7].split(',')]
    npre = int(a[8]) if len(a) > 8 else 90
    with open(path) as f:
        for i, ln in enumerate(f):
            if i == line:
                d = json.loads(ln)
                break
    D = TP.record(d, sigma, cj)
    steps = HM.r3_steps()
    nsteps = len(steps)
    pre = steps[:npre - HM.N0]
    print(json.dumps(dict(src=d.get('src'), line=line, sigma=sigma, cj=cj, nsteps=nsteps, npre=npre)), flush=True)
    for F in flist:
        cl = cells(D, F)
        npass_pre = 0
        npass_full = 0
        fails_pre = {}
        fails_full = {}
        worst = {s: 0.0 for s in PRE_OUT}
        for cc, ch in cl:
            env, X = env1(D, cc, ch, ks)
            out, why = HM.run_prog(pre, HM.N0, dict(env), X)
            if out is None:
                fails_pre[str(why)] = fails_pre.get(str(why), 0) + 1
            else:
                npass_pre += 1
                for s in PRE_OUT:
                    r, c = relrad(out[s], ch)
                    q = r / c if c else float('inf')
                    worst[s] = max(worst[s], q)
            env, X = env1(D, cc, ch, ks)
            out, why = HM.run_prog(steps, HM.N0, env, X)
            if out is None:
                fails_full[str(why)] = fails_full.get(str(why), 0) + 1
            else:
                npass_full += 1
        print(json.dumps(dict(F=F, ncells=len(cl), pass_pre=npass_pre, pass_full=npass_full,
                              fails_pre=fails_pre, fails_full=fails_full,
                              worst_rel={str(s): float('%.3g' % worst[s]) for s in PRE_OUT})), flush=True)


if __name__ == '__main__':
    main()
