#!/usr/bin/env python3
"""ea_emit_v2.py:
  * FRAMES plain / sd (rotated records rot = 1: env3 inputs 0 / 1 -> s - d / s + d; the R5 KG-scale interval stage 1 with the rotated
    env1 wrapper, as rI_red_probe_v12 / va_probe_v1);
  * PER-BRANCH method: eaB (MUPOS1.WPE.eaB) or, for the zeta = 1 branches when the program carries VA_<br> outputs, the SEGMENT test
    (VA rectangle avoids (-s)(0, S], S = mhi^3 (1+thi^2)((1+thi^2)^2 + thi^3 mhi) / (tlo^4-1)^3, S = inf on cells with tlo = 1 = the
    cone test; needs lo(BD) > 0, lo(m5) > 0, 1 <= tlo, mhi thi^3 < (1 + tlo^2)^2);
  * t-cover: narrow cells near t = 1 (1024:1028, 1028:1032, 1032:1040, 1040:1056, 1056:1088, 1088:1152), then width t/WREL to 4464;
    bisection up to TMAXD; box-outer quad splits up to MAXD.
  * slots from the program JSON: outputs m5, msum, BD_<br>, VA_<br> (optional); BN per branch from outputs BN_<zA> or step names <zA>_BN.
TWIN_ONLY now (Lean emission of the cut-program leaves comes with its producer); manifest row per lift: status, leaves (box, t, methods),
evals, secs.
usage: ea_emit_v2.py LIFTS.tsv OUTMAN PROGJSON FRAME G WREL TMAXD MAXD MAXEVALS [SHARD/NSH]
LIFTS.tsv: path idx sigma [extra columns kept as 'tag'] (records carry the frame's chart; FRAME sd needs rot = 1)."""
import json
import os
import sys
import time
from fractions import Fraction as Fr

sys.set_int_max_str_digits(0)
import ea_emit_v1 as EM  # noqa: E402

BB, PV, TP, T, X, M1, M2, GC, R5, HM = EM.BB, EM.PV, EM.TP, EM.T, EM.X, EM.M1, EM.M2, EM.GC, EM.R5, EM.HM
BRN = EM.BRN
SIG = {'z0pp': 1, 'z0pm': 1, 'z0mp': -1, 'z0mm': -1}
NARROW = [(1024, 1028), (1028, 1032), (1032, 1040), (1040, 1056), (1056, 1088), (1088, 1152)]


def set_frame(frame):
    if frame != 'sd':
        return
    _env3 = BB.env3

    def env3R(K_, d_, o_, hb_, ks_, tcell_):
        e_ = _env3(K_, d_, o_, hb_, ks_, tcell_)
        if e_ is None:
            return e_
        p0, p1 = e_[0][0], e_[1][0]
        e_[0] = (T.csub(K_, p0, p1), [], 0)
        e_[1] = (T.cadd(K_, p0, p1), [], 0)
        return e_
    BB.env3 = env3R
    _env1 = R5.RS.env1

    def env1R(D_, cell_c, cell_h, ks_, huge=False):
        env_, X_ = _env1(D_, cell_c, cell_h, ks_, huge=huge)
        if env_ is None:
            return env_, X_
        c0, c1 = cell_c[0], cell_c[1]
        env_[0] = ((c0 - c1, [2 ** 80, -(2 ** 80)], TP.qz(2), 0), TP.T.tconst(0, 2))
        env_[1] = ((c0 + c1, [2 ** 80, 2 ** 80], TP.qz(2), 0), TP.T.tconst(0, 2))
        return env_, X_
    R5.RS.env1 = env1R


def seg_ok(L, sg, S):
    cr, ci, e, rr, ri, f = L
    if ri * 2 ** e < abs(ci) * 2 ** f:
        return True
    if rr * 2 ** e < sg * cr * 2 ** f:
        return True
    return S is not None and Fr(sg * cr, 2 ** e) + Fr(rr, 2 ** f) < -S


class Prog:
    pass


def load_prog(pj, G):
    pr = json.load(open(pj))
    outs = {k_: int(v) for k_, v in pr['outputs'].items()}
    outs.update({k_: int(v) for k_, v in pr.get("cut_outputs", {}).items()})
    names = {int(s['slot']): s['name'] for s in pr['steps']}
    byname = {v: k for k, v in names.items()}
    P = Prog()
    P.br = []
    for nm in BRN:
        zA = nm[:3]
        kN = outs.get("BN_" + zA, outs.get(zA + "_BN", byname.get(zA + "_BN")))
        kD = outs['BD_' + nm]
        kV = outs.get('VA_' + nm)
        P.br.append((nm, kN, kD, kV))
    P.m5, P.ms = outs['m5'], outs['msum']
    P.slots = sorted(set([P.m5, P.ms] + [b[1] for b in P.br] + [b[2] for b in P.br] + [b[3] for b in P.br if b[3] is not None]))
    P.K = T.mk_kit(G, 128, 1024)
    P.prog, P.regOf = GC.kc_compile([(s['kind'], s['x']) for s in pr['steps']])
    P.Es = {int(s): int(v) for s, v in pr['slot_exponents'].items()}
    return P


def eval_leaf(P, R, box, tcell):
    a, b = tcell
    tc, ht = (a + b) * EM.SC69, (b - a) * EM.SC69
    o = [box[0][0] - R.D['pc'][0], box[0][1] - R.D['pc'][1]]
    O = X.AffOps(P.K, M2.radM2(P.K, R.d))
    env = BB.env3(P.K, R.d, o, [box[1][0], box[1][1]], R.ks, tcell)
    if env is None:
        return None, 'noenv'
    regs1, f1 = X.akvalues(O, env, M1.frontM(False))
    env2 = [X.tget(O, regs1, r) for r in M1.outsM(False)[:24]]
    regs2, f2 = X.akvalues(O, env2, P.prog)
    if not (f1 and f2):
        return None, 'flags %s %s' % (f1, f2)
    lits = {}
    for s_ in P.slots:
        hd = (P.regOf[s_],) + tuple(M2.hull_data2(P.K, O.collapse(X.tget(O, regs2, P.regOf[s_]))))
        lits[s_] = (hd, M2.lit_of2(P.K.S, s_, hd))
    L = {s: EM.rlx(P.Es.get(s, 0), (v[1][1], v[1][2])) for s, v in lits.items()}
    lw, lms = L[P.m5], L[P.ms]
    tlo, thi = Fr(a, 1024), Fr(b, 1024)
    if not EM.rlo(lw) > 0:
        return None, 'lo(m5) <= 0'
    mhi, mn, mk = EM.dyadic_up(EM.ETA1 * EM.rhi(lms) / ((1 + tlo ** 2) * EM.rlo(lw)))
    if not EM.win_ok(tc, ht, lw, lms, mhi):
        return None, 'winOKW2 false'
    hw4 = EM.rhi(lw) ** 4
    pm = (1 + thi ** 2) ** 3 * mhi ** 3 + (thi ** 3 + thi ** 5) * mhi ** 4
    S = None if a <= 1024 else (mhi ** 3 * (1 + thi ** 2) * ((1 + thi ** 2) ** 2 + thi ** 3 * mhi)) / (tlo ** 4 - 1) ** 3
    corner_ok = tlo >= 1 and mhi * thi ** 3 < (1 + tlo ** 2) ** 2
    meth, worst = [], 0.0
    for nm, kN, kD, kV in P.br:
        loN, loD = EM.rlo(L[kN]), EM.rlo(L[kD])
        if loN > 0 and loD > 0 and EM.rhi(L[kD]) ** 3 * hw4 * pm < loN ** 3:
            meth.append('ea')
            worst = max(worst, float(EM.rhi(L[kD]) ** 3 * hw4 * pm / loN ** 3))
            continue
        if kV is not None and nm in SIG and loD > 0 and corner_ok and seg_ok(L[kV], SIG[nm], S):
            meth.append('cone' if S is None else 'seg')
            continue
        return None, 'fail %s' % nm
    return dict(box=box, t=(a, b), tc=tc, ht=ht, mhi=(mn, mk), meth=meth, worst=worst,
                hs2=[lits[s][0] for s in P.slots], lits={s: lits[s][1] for s in P.slots}), 'ok %s' % ''.join(m[0] for m in meth)


def tcells(wrel):
    cells = list(NARROW)
    a = NARROW[-1][1]
    while a < EM.THI0:
        b = min(EM.THI0, a + max(1, a // wrel))
        cells.append((a, b))
        a = b
    return cells


def tcover(P, R, box, wrel, tmaxd, st, maxevals):
    out = []

    def rec(tc_, td):
        if st['evals'] >= maxevals:
            return False
        st['evals'] += 1
        t0 = time.time()
        lf, msg = eval_leaf(P, R, box, tc_)
        st['secs'] += time.time() - t0
        print('    box %s t %d:%d td %d %s (%.1f s)' % (box[1], tc_[0], tc_[1], td, msg, time.time() - t0), flush=True)
        if lf is not None:
            out.append(lf)
            return True
        if td < tmaxd and tc_[1] - tc_[0] >= 2:
            m = (tc_[0] + tc_[1]) // 2
            return rec((tc_[0], m), td + 1) and rec((m, tc_[1]), td + 1)
        st.setdefault('fails', []).append([tc_[0], tc_[1], msg])
        return False
    for c in tcells(wrel):
        if not rec(c, 0):
            return None
    return out


def box_rec(P, R, box, bd, maxd, wrel, tmaxd, st, maxevals, cells):
    cov = tcover(P, R, box, wrel, tmaxd, st, maxevals)
    if cov is not None:
        cells.append((box, cov))
        return 'MinkALeaf.Tr.lf'
    if bd >= maxd:
        return None
    L, Rr = EM.halves(box, 0)
    sub = []
    for bx in [b2 for b1 in (L, Rr) for b2 in EM.halves(b1, 1)]:
        s = box_rec(P, R, bx, bd + 1, maxd, wrel, tmaxd, st, maxevals, cells)
        if s is None:
            return None
        sub.append(s)
    return '(MinkALeaf.Tr.nd 0 (MinkALeaf.Tr.nd 1 %s %s) (MinkALeaf.Tr.nd 1 %s %s))' % tuple(sub)


def main():
    a = sys.argv[1:]
    lifts, outman, pj, frame = a[0], a[1], a[2], a[3]
    G, wrel, tmaxd, maxd, maxevals = (int(v) for v in a[4:9])
    shard, nsh = (int(a[9].split('/')[0]), int(a[9].split('/')[1])) if len(a) > 9 else (0, 1)
    BB.LABELS[0] = True
    BB.HT_PLUS[0] = 0
    set_frame(frame)
    P = load_prog(pj, G)
    R5.use_prog(EM.JK + 'r5hkprog_V1.json', R5.LAY5, 94)
    HM.RCP2 = True
    steps_hk = HM.r3_steps()
    done = set()
    if os.path.exists(outman):
        for ln in open(outman):
            r = json.loads(ln)
            done.add((r['path'], r['idx'], r['sigma']))
    man = open(outman, 'a')
    cache = {}
    k = -1
    for ln in open(lifts):
        f = ln.rstrip('\n').split('\t')
        if len(f) < 3 or not f[1].isdigit():
            continue
        k += 1
        if k % nsh != shard:
            continue
        path, idx, sigma = f[0], int(f[1]), int(f[2])
        if (path, idx, sigma) in done:
            continue
        t0 = time.time()
        if path not in cache:
            cache.clear()
            cache[path] = open(path).read().split('\n')
        dd = json.loads(cache[path][idx])
        row = dict(path=path, idx=idx, sigma=sigma, tag=f[3:], frame=frame, G=G, prog=os.path.basename(pj))
        if dd.get('chart', 'plain') == 'huge' or (frame == 'sd') != (dd.get('rot') == 1):
            row.update(status='skip_chart', chart=dd.get('chart'), rot=dd.get('rot'))
            man.write(json.dumps(row) + '\n')
            man.flush()
            continue
        R = EM.Rec()
        D = TP.record(dd, bool(sigma), False)
        R.D = D
        R.d = dict(pc=list(D['pc']), h=list(D['h']), rR=list(D['rR']), rI=list(D['rI']),
                   P=[[(p_, q_, v) for (p_, q_), v in D['P'][j].items()] for j in range(12)])
        per = PV.rec_stage1(D, False, steps_hk, 4)
        if per is None:
            row.update(status='nostage1', secs=round(time.time() - t0, 1))
            man.write(json.dumps(row) + '\n')
            man.flush()
            print('%s:%d:%d nostage1' % (os.path.basename(path), idx, sigma), flush=True)
            continue
        R.ks = per[3]
        st = dict(evals=0, secs=0.0)
        cells = []
        root = ([int(x) for x in D['pc'][:2]], [int(x) for x in D['h'][:2]])
        print('%s:%d:%d start' % (os.path.basename(path), idx, sigma), flush=True)
        tree = box_rec(P, R, root, 0, maxd, wrel, tmaxd, st, maxevals, cells)
        nl = sum(len(c[1]) for c in cells)
        meths = {}
        for c in cells:
            for lf in c[1]:
                for m_ in lf['meth']:
                    meths[m_] = meths.get(m_, 0) + 1
        row.update(status='pass' if tree is not None else 'fail', ks=list(R.ks), evals=st['evals'], twin_secs=round(st['secs'], 1),
                   ncells=len(cells), nleaves=nl, tree=tree, meths=meths, fails=st.get('fails', [])[:6],
                   leaves=[dict(box=[list(map(str, c[0][0])), list(map(str, c[0][1]))], t=list(lf['t']), meth=''.join(m_[0] for m_ in lf['meth']),
                                worst=lf['worst']) for c in cells for lf in c[1]], secs=round(time.time() - t0, 1))
        man.write(json.dumps(row) + '\n')
        man.flush()
        print('%s:%d:%d %s cells %d leaves %d evals %d (%.1f s)' % (os.path.basename(path), idx, sigma, row['status'], len(cells), nl,
                                                                    st['evals'], row['secs']), flush=True)
    man.close()


if __name__ == '__main__':
    main()
