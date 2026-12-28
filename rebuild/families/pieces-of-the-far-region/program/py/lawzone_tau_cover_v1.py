#!/usr/bin/env python3
"""lawzone_tau_cover_v1: EXACT lookahead cover of one side of the law-zone TAU chart.

Certificate = lawzone_emit_tau_v1.build_class (my copy py/kit_owner/lawzone_emit_tau_v1_copy.py, original sha16 3e71a75a7f1b7b29,
only the KIT path line changed; CE trees unchanged), all 5 classes, all records killed (no escaper in the tau chart).
Pieces: p in [p0, p1], Lam in [L0, L1], tau in [t0, t1] with exact rational ends (bisections of an initial grid); box data exactly as
lawzone_emit_tau_v1.main: q-hull over the 4 corners of (p + Lam) / (1 + p), e-hull over the 4 corners of tau Lam, pcm rounding;
ehi = max(|pcA2 - hA2|, |pcA2 + hA2|) as there.  A failing piece is tried along each axis (Lam, p, tau; 2 halves each); the axis with the
most passing halves is kept (ties: Lam, p, tau; all-fail: round robin by depth); failing halves split again up to MAXD single splits.
Leaves -> OUT (TSV: status depth p0 p1 L0 L1 t0 t1 failcls cpu_s); exact volume check.
usage: lawzone_tau_cover_v1.py P0 P1 NP L0 L1 NL T0 T1 NT MAXD NPROC OUT      (exact fractions a/b; NP / NL / NT initial cells)
"""
import sys, time, importlib.util
from fractions import Fraction as Fr
import multiprocessing as mpc
import mpmath as mp

HERE = __import__('os').path.normpath(__import__('os').path.dirname(__import__('os').path.abspath(__file__)) + '/..')
spec = importlib.util.spec_from_file_location('lt', HERE + '/py/kit_owner/lawzone_emit_tau_v1_copy.py')
lt = importlib.util.module_from_spec(spec)
sys.modules['lt'] = lt
spec.loader.exec_module(lt)
mp.mp.dps = 50
S3C, S3H, pcm = lt.S3C, lt.S3H, lt.pcm
ALLCL = ['11', '1w', 'w1', 'ww', 'ww2']


def M(x):
    return mp.mpf(x.numerator) / x.denominator


def box_data(p0, p1, L0, L1, t0, t1):
    p0, p1, L0, L1, t0, t1 = M(p0), M(p1), M(L0), M(L1), M(t0), M(t1)
    qs = [(pp + ll) / (1 + pp) for pp in (p0, p1) for ll in (L0, L1)]
    q0, q1 = min(qs), max(qs)
    es = [tt * ll for tt in (t0, t1) for ll in (L0, L1)]
    e0, e1 = min(es), max(es)
    pcL, hL = map(list, zip(pcm(p0, p1), pcm(q0, q1), pcm(t0, t1), (S3C, S3H)))
    pcA = [pcm(p0 * p0, p1 * p1)[0], pcm(q0 * q0, q1 * q1)[0], pcm(e0, e1)[0], S3C]
    hA = [pcm(p0 * p0, p1 * p1)[1], pcm(q0 * q0, q1 * q1)[1], pcm(e0, e1)[1], S3H]
    ehi = max(abs(pcA[2] - hA[2]), abs(pcA[2] + hA[2]))
    return pcA, hA, pcL, hL, ehi


def certify(piece):
    t0 = time.process_time()
    fail = ''
    try:
        pcA, hA, pcL, hL, ehi = box_data(*piece)
    except Exception:
        return (piece, 'box', time.process_time() - t0)
    for cn in ALLCL:
        try:
            R = lt.build_class(cn, pcA, hA, pcL, hL, ehi)
            ok = R['ok']
        except Exception:
            ok = False
        if not ok:
            fail = cn
            break
    return (piece, fail, time.process_time() - t0)


def halves(piece, axis):
    p0, p1, L0, L1, t0, t1 = piece
    if axis == 0:
        m = (L0 + L1) / 2
        return [(p0, p1, L0, m, t0, t1), (p0, p1, m, L1, t0, t1)]
    if axis == 1:
        m = (p0 + p1) / 2
        return [(p0, m, L0, L1, t0, t1), (m, p1, L0, L1, t0, t1)]
    m = (t0 + t1) / 2
    return [(p0, p1, L0, L1, t0, m), (p0, p1, L0, L1, m, t1)]


def vol(piece):
    p0, p1, L0, L1, t0, t1 = piece
    return (p1 - p0) * (L1 - L0) * (t1 - t0)


def main():
    a = sys.argv
    P0, P1, NPc = Fr(a[1]), Fr(a[2]), int(a[3])
    L0, L1, NL = Fr(a[4]), Fr(a[5]), int(a[6])
    T0, T1, NT = Fr(a[7]), Fr(a[8]), int(a[9])
    MAXD, NPROC, OUT = int(a[10]), int(a[11]), a[12]
    work = []
    for i in range(NPc):
        for j in range(NL):
            for k in range(NT):
                work.append((P0 + (P1 - P0) * i / NPc, P0 + (P1 - P0) * (i + 1) / NPc, L0 + (L1 - L0) * j / NL, L0 + (L1 - L0) * (j + 1) / NL,
                             T0 + (T1 - T0) * k / NT, T0 + (T1 - T0) * (k + 1) / NT))
    print('INIT pieces %d (p [%s, %s] / %d, Lam [%s, %s] / %d, tau [%s, %s] / %d, MAXD %d, NPROC %d)' % (len(work), P0, P1, NPc, L0, L1, NL,
          T0, T1, NT, MAXD, NPROC), flush=True)
    leaves, cpu, t0w = [], 0.0, time.time()
    with mpc.get_context('fork').Pool(NPROC) as pool:
        res = pool.map(certify, work, chunksize=1)
        failing = []
        for piece, fl, dt in res:
            cpu += dt
            if not fl:
                leaves.append((0, piece, dt))
            else:
                failing.append((piece, fl))
        print('level 0 done: leaves %d failing %d cpu %.0f s wall %.0f s' % (len(leaves), len(failing), cpu, time.time() - t0w), flush=True)
        depth = 0
        while failing and depth < MAXD:
            cands = []
            for piece, fl in failing:
                for ax in (0, 1, 2):
                    cands += halves(piece, ax)
            res = pool.map(certify, cands, chunksize=1)
            newfail, nax = [], [0, 0, 0]
            for i in range(len(failing)):
                rs = res[6 * i:6 * i + 6]
                for r in rs:
                    cpu += r[2]
                npass = [sum(1 for r in rs[2 * ax:2 * ax + 2] if not r[1]) for ax in (0, 1, 2)]
                ax = max((0, 1, 2), key=lambda k: (npass[k], -k)) if max(npass) > 0 else depth % 3
                nax[ax] += 1
                for piece, fl, dt in rs[2 * ax:2 * ax + 2]:
                    if not fl:
                        leaves.append((depth + 1, piece, dt))
                    else:
                        newfail.append((piece, fl))
            failing = newfail
            depth += 1
            print('level %d done: leaves %d failing %d (axes Lam %d p %d tau %d) cpu %.0f s wall %.0f s' % (depth, len(leaves), len(failing),
                  nax[0], nax[1], nax[2], cpu, time.time() - t0w), flush=True)
    dom = (P1 - P0) * (L1 - L0) * (T1 - T0)
    vsum = sum(vol(pc) for d, pc, dt in leaves) + sum(vol(pc) for pc, fl in failing)
    with open(OUT, 'w') as f:
        for d, pc, dt in leaves:
            f.write('PASS\t%d\t%s\t-\t%.1f\n' % (d, '\t'.join(str(x) for x in pc), dt))
        for pc, fl in failing:
            f.write('FAIL\t%d\t%s\t%s\t0\n' % (depth, '\t'.join(str(x) for x in pc), fl))
    print('COVER leaves %d fails %d cpu %.0f s (%.3f core-h) wall %.0f s; exact volume check %s' % (len(leaves), len(failing), cpu, cpu / 3600,
          time.time() - t0w, 'OK' if vsum == dom else 'MISMATCH'), flush=True)


if __name__ == '__main__':
    main()
