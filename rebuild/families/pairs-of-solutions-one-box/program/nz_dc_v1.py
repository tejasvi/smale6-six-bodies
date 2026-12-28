#!/usr/bin/env python3
"""nz_dc_v1"""


import importlib.util
import json
import sys

sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import pk2_exact_v1 as X
import pk2_xg_twin_v2 as XT
import pk2_mixtm5_twin_v1 as MT
import pk2_gen_v7 as G


def load(path):
    spec = importlib.util.spec_from_file_location('pk2_nz_module', path)
    RM = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(RM)
    return RM


def nz_body(RM, N):
    """trace nz(x, p) once on the chart inputs var 0 .. N + 2 (pk2_gen_v7.chart_body with M outputs)"""
    P = G.Prog()
    x = [G.Reg(P, P.var(a)) for a in range(N)]
    p = [G.Reg(P, P.var(N + b)) for b in range(3)]
    outs = RM.nz(x, p)
    nzOut = []
    for i, r_ in enumerate(outs):
        if not isinstance(r_, G.Reg):
            raise ValueError('expression %d is a constant' % i)
        nzOut.append(r_.i)
    body = P.ins[N + 3:]
    assert P.ins[:N + 3] == [('var', a) for a in range(N + 3)]
    assert G.wfB(N + 3, body), 'nz body not well formed'
    assert all(o < N + 3 + len(body) for o in nzOut)
    return body, nzOut


def main():
    C = json.load(open(sys.argv[1]))
    RM = load(sys.argv[2])
    assert C.get('params') == 'ppoly'
    single = C.get('builder') == 'XGSingleV1.buildProg1'
    N = C['N']
    assert RM.NX == N, 'NZ module NX %d != chart NX %d' % (RM.NX, N)
    nu = N if single else N - 1
    S, WD = C['SDATA'], C['wd']
    KR = MT.mk_kit(C['LR'], S, 192)
    IR = XT.MixI(KR)
    OR = XT.XOpsG(IR, 10)
    ts6 = MT.monos(C.get('DC', 6))
    tsL = MT.monos(C['DY']) if single else MT.monos(1)
    pcs = [[(tuple(t), int(c)) for t, c in cs] for cs in C['pcs']]
    par_st = [[(int(a), int(b)) for a, b in st] for st in C['par_st']]
    lam_st = [[(int(a), int(b)) for a, b in st] for st in C['lam_st']]
    cen_st = [[(int(a), int(b)) for a, b in st] for st in C['cen_st']]
    radN = C['radN']
    parR = [XT.gparX(KR, cs) for cs in pcs] + [XT.gdataX(KR, WD, ts6, st) for st in par_st] + \
        [XT.gdataX(KR, WD, tsL, st) for st in lam_st]
    cenR = [XT.gdataX(KR, WD, ts6, cen_st[l]) for l in range(nu)]
    envE = parR + [XT.gwiden(cenR[l], radN[l] + radN[nu + l]) for l in range(nu)]
    body, nzOut = nz_body(RM, N)
    M = len(nzOut)
    if single:
        inp = lambda a: 2 * N + 3 + a if a < N else a - N
        Q = G.varsP(2 * N + 3) + [('add', 3 + j, N + 3 + j) for j in range(N)] + [G.relocIns(N + 3, 3 * N + 3, inp, t) for t in body]
        regsI = [G.rmap(N + 3, 3 * N + 3, inp, nzOut[i]) for i in range(M)]
    else:
        J = C['J']
        cl = [tuple(c) for c in C['cl']]
        inp = lambda a: G.inpR(N, J, a)
        Q = G.varsP(G.lV(N)) + G.frame1P(J, G.lKP(N), N - 1) + G.frame2L(cl, G.lKP(N), G.lZ(N), N - 1) + \
            [('sub', 3 + J, G.lZ(N) + 3 * (N - 1))] + [G.relocIns(N + 3, G.lBB(N), inp, t) for t in body]
        regsI = [G.rmap(N + 3, G.lBB(N), inp, nzOut[i]) for i in range(M)]
    print('NZ body %d ins (%d mul), %d expressions; Q %d ins (%s frame)' % (
        len(body), sum(1 for t in body if t[0] == 'mul'), M, len(Q), 'single' if single else 'pair'), flush=True)
    regs = X.tvalues(OR, envE, Q)
    cs, ok = [], True
    for i in range(M):
        m = X.tget(OR, regs, regsI[i])
        if m.cs:
            c0r, c0i = MT.c0(KR, m.cs[0][0]), MT.c0(KR, m.cs[0][1])
        else:
            c0r, c0i = 0, 0
        d = XT.gsub(IR, m, XT.gcstD(IR, c0r, c0i, S))
        rx = int(XT.gmagN(IR, d))
        pas = rx < max(abs(c0r), abs(c0i))
        ok = ok and pas
        cs.append([int(c0r), int(c0i), S, rx])
        print('nz%-2d centre %.6e %+.6ei  radius %.3e  ratio %.3g  %s' % (
            i, c0r / 2.0 ** S, c0i / 2.0 ** S, rx / 2.0 ** S, rx / max(1, max(abs(c0r), abs(c0i))), 'PASS' if pas else 'FAIL'),
            flush=True)
    json.dump({'cert': sys.argv[1], 'nzmod': sys.argv[2], 'single': single, 'M': M, 'nzBody': body, 'nzOut': nzOut, 'cs': cs,
               'ok': ok, 'S': S}, open(sys.argv[3], 'x'))
    print('NZ %s; wrote %s' % ('PASS' if ok else 'FAIL', sys.argv[3]), flush=True)
    sys.exit(0 if ok else 3)


if __name__ == '__main__':
    main()
