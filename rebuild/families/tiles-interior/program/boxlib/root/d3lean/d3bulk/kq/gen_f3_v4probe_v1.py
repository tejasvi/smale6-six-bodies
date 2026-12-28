#!/usr/bin/env python3

import argparse
import hashlib
import os
import sys

S = 'BOXLIB'
sys.path.insert(0, S + '/d3lean/d3bulk/kq')
import gen_f3_leaf_v2 as V2

V1 = V2.V1
R, PV, P, KL, KC = V1.R, V1.PV, V1.P, V1.KL, V1.KC
SELF = hashlib.sha256(open(os.path.abspath(__file__), 'rb').read()).hexdigest()[:16]
LADDER = [(16, 2, 16, 3, 24), (12, 2, 20, 3, 32), (8, 3, 24, 8, 32), (0, 99, 0, 99, 0)]

def digs(P, SL):
    if P == 0:
        return {}
    n, half = (abs(P).bit_length() // SL + 2, 1 << SL - 1)
    q = P + ((1 << SL * n) - 1) // ((1 << SL) - 1) * half
    b = q.to_bytes(SL * n // 8 + 2, 'little')
    if SL % 8:
        d = [q >> SL * k & (1 << SL) - 1 for k in range(n)]
    else:
        w = SL // 8
        d = [int.from_bytes(b[w * k:w * k + w], 'little') for k in range(n)]
    return {k: v - half for k, v in enumerate(d) if v != half}

def undigs(dg, SL):
    return sum(v << (SL * p) for p, v in dg.items())

def deg_map(ly):
    return {ly.idx(a): sum(a) for a in ly.K}

def rnd_rel(P, SL, DEG, T, K):
    dg = digs(P, SL)
    assert all(p in DEG for p in dg), 'digit off the kept slots'
    dg = {p: v for p, v in dg.items() if DEG[p] <= T}
    if K and dg:
        e = max(0, max(abs(v) for v in dg.values()).bit_length() - K)
        if e:
            dg = {p: ((v + (1 << (e - 1))) >> e) << e for p, v in dg.items()}
    return undigs(dg, SL)

def rnd_abs(P, SL, E):
    if not E:
        return P
    return undigs({p: ((v + (1 << (E - 1))) >> E) << E for p, v in digs(P, SL).items()}, SL)

def kill_data(L, cenD, seedD):

    ly = L['ly']
    cms = [R.cm_mk(ly, *p) for p in cenD]
    sms = [R.cm_mk(ly, *p) for p in seedD]
    if not (all(c[1] for c in cms) and all(s[1] for s in sms)):
        return None
    resk, okp = R.eval_prog(ly, L['kprog'], [R.cm_adde(c[0], r) for c, r in zip(cms, L['rad'])], L['pins'],
                            [s[0] for s in sms])
    if not okp:
        return None
    A1, M5, L0, Nm, Q = [R.node_at(resk, k) for k in L['KO']]
    kt = P.kill_tests(ly, A1, M5, L0, Nm, Q)
    for test in (1, 4, 3):
        if test not in kt['passing']:
            continue
        kd = (test, KL.lo_best(ly, M5), KL.lo_best(ly, L0), KL.lo_best(ly, Nm))
        if KC.kill_check_c(ly, L['dU'], L['kprog'], L['KO'][:4], cenD, L['rad'], L['pins'], seedD, L['qs'], kd):
            return kd
    return None

def round_leaf(L):
    ly = L['ly']
    SL, DEG = ly.s, deg_map(ly)
    for li, (cE, yT, yK, sT, sK) in enumerate(LADDER):
        cenD = [(rnd_abs(a, SL, cE), rnd_abs(b, SL, cE)) for a, b in L['cenD']]
        Ym = []
        ok = True
        for row in L['Ym']:
            rr = []
            for m in row:
                mm, o = R.cm_mk(ly, rnd_rel(m[0], SL, DEG, yT, yK), rnd_rel(m[1], SL, DEG, yT, yK))
                ok = ok and o
                rr.append(mm)
            Ym.append(rr)
        seedD = [(rnd_rel(a, SL, DEG, sT, sK), rnd_rel(b, SL, DEG, sT, sK)) for a, b in L['seedD']]
        if not ok or not all(R.cm_mk(ly, *p)[1] for p in cenD):
            continue
        kr = PV.krawczyk(ly, L['sys2'], cenD, Ym, L['pins'], L['rad'])
        if kr['st'] != 'PASS':
            print('  level %d tube %s margin %+.3e' % (li, kr['st'], kr['margin']), flush=True)
            continue
        kd = kill_data(L, cenD, seedD)
        if kd is None:
            print('  level %d kill FAIL' % li, flush=True)
            continue
        Lr = dict(L)
        Lr.update(cenD=cenD, Ym=Ym, seedD=seedD, kd=kd, level=li, kr_v2=kr)
        return Lr
    return None

def size_stats(L):
    ly = L['ly']
    SL = ly.s
    nz = lambda P: len(digs(P, SL))
    bits = lambda P: sum(abs(v).bit_length() for v in digs(P, SL).values())
    Y = [c for row in L['Ym'] for m in row for c in (m[0], m[1])]
    cen = [c for p in L['cenD'] for c in p]
    sd = [c for p in L['seedD'] for c in p]
    return dict(Y_digits=sum(nz(P) for P in Y), Y_bits=sum(bits(P) for P in Y), cen_digits=sum(nz(P) for P in cen),
                cen_bits=sum(bits(P) for P in cen), seed_digits=sum(nz(P) for P in sd), seed_bits=sum(bits(P) for P in sd))

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cmd', choices=['check', 'probe'])
    ap.add_argument('rec')
    ap.add_argument('tag')
    ap.add_argument('outdir')
    ap.add_argument('--cls', action='append', default=[])
    ap.add_argument('--base', action='store_true')
    a = ap.parse_args()
    eb = PV.engine_check()
    print('gen_f3_v4probe_v1 sha16 %s | gen_f3_leaf_v2 %s | gen_f3_leaf_v1 %s | engine %s' % (
        SELF, V2.SELF, V1.SELF, 'OK' if not eb else 'MISMATCH %s' % eb), flush=True)
    assert not eb
    rec = PV.load(a.rec)
    src = os.path.relpath(a.rec, S)
    files = []
    for v in a.cls:
        d, ci = (int(t) for t in v.split(':'))
        L = V1.leaf_data(rec, ci)
        assert L['d'] == d and not L['chart'], 'class %d is d%d chart %s' % (ci, L['d'], L['chart'])
        print('BASE d%d %s' % (d, V1.verdict_line(L)), flush=True)
        assert V1.all_ok(L), 'base checks fail'
        print('  base sizes %s kd %s' % (size_stats(L), L['kd']), flush=True)
        Lr = round_leaf(L)
        assert Lr is not None, 'no ladder level passes for class %d' % ci
        print('ROUND d%d class %d level %d tube PASS margin %+.3e B %.4f kd %s sizes %s' % (
            d, ci, Lr['level'], Lr['kr_v2']['margin'], Lr['kr_v2']['maxBrow'], Lr['kd'], size_stats(Lr)), flush=True)
        if a.cmd != 'probe':
            continue
        for tag, LL in ([(a.tag, Lr)] + ([(a.tag + 'b', L)] if a.base else [])):
            if not os.path.exists(os.path.join(a.outdir, 'PTMF3Leaf_Pack%d_v2.lean' % d)):
                files.append(V2.pack_module(d, LL['ly'], a.outdir))
            files.append(V2.pins_module(tag, d, LL['ly'], LL['pins'], rec, src, a.outdir))
            files.append(V2.tube_module(tag, LL, 'H', src, a.outdir))
            files.append(V2.tube_module(tag, LL, 'H', src, a.outdir, fast=True))
            files.append(V2.kill_module(tag, LL, 'H', src, a.outdir))
    for f in files:
        print('WROTE %s %d bytes sha16 %s' % (f['path'], f['bytes'], f['sha16']), flush=True)
    return 0

if __name__ == '__main__':
    sys.exit(main())
