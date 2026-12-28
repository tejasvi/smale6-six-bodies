#!/usr/bin/env python3
"""ebaff_batch_v1.py:
kit axis 2 (the twin of SymTM.MonoS3.monoStage1B3 = my Lean SymTMMonoStage1V3), ADAPTIVE record-cell trees per t-cell.
it is split in two along dim 0 and then dim 1 (EH.halves, 4 children = one depth level) up to depth MAXD; a box still failing at MAXD makes
the t-cell FAIL.  Twin = X.akvalues over X.AffOps (complex radius symbols) on the COMPILED program (gen_ebcell_v1.kc_compile = mirror of
JK2KG.KC.compileProg with a Step.sqrt -> 'r' case), env = monoEnv2 with slot 8 := linC2 (tc, ht) on axis 2, front frontM(huge) /
outsM(huge) as SymTM.MonoS1.  Kit mk_kit(2, S, W).  Output: one JSON line per lift: status (pass / fail / skip), per t-cell tree
(nested [dim, L, R] / 'lf' / 'FAIL'), leaves, evals, max depth, worst lhs / lo(Z), seconds.
of (1 + T^2)(T^2 - 1 - W) (= SymTM.Mono4.monoEnv4, sqrtOK of both arguments required).
usage: python3 -I -B ebaff_batch_v1.py LIFTS.tsv OUT.jsonl PROGJSON TCELLS MAXD S W G [SHARD/NSH] [MAXEVALS] [labels]   (G = kit degree)"""
import json
import math
import sys
import time

sys.set_int_max_str_digits(0)
import gen_ebcell_v1 as GC  # noqa: E402
import ts_prod_v9 as PV  # noqa: E402
import mixtm4_twin_v1 as T  # noqa: E402
import mixfact_twin_v1 as F  # noqa: E402
import m9mixr_twin_v1 as RR  # noqa: E402
import symtm_exact_v1 as X  # noqa: E402
import symtm_mono_v1 as M1  # noqa: E402
import symtm_mono_v2 as M2  # noqa: E402
import eblab_chkR_v1 as CK  # noqa: E402

TP, R5, HM, EH = PV.TP, PV.R5, PV.HM, PV.EH
JK = (__import__('os').path.dirname(__import__('os').path.abspath(__file__)) + '/')
SC80 = 2 ** 80
CW = 1046960471077192669696698   # floor(sqrt3 2^79) = SymTM.Mono4.cW
LABELS = [False]
TDEN = [1024]
FRAME = ['plain']  # 'sd': rotated records, env slots 0 / 1 = csub / cadd of the parameter TMs (Lean SymTM.Mono4R.monoEnv4R)
HT_PLUS = [1]



def env3(K, d, o, hb, ks, tcell):
    env = M2.monoEnv2(K, d, o, hb, ks)
    tlo, thi = tcell
    tc = (tlo + thi) * SC80 // (2 * TDEN[0])
    ht = (thi - tlo) * SC80 // (2 * TDEN[0]) + HT_PLUS[0]
    env[8] = (M2.linC2(K, tc, ht, 2), [], 0)
    if LABELS[0]:
        env[11] = (F.ccstD(K, 0, SC80, 80), [], 0)
        W = M2.restC2(K, (-(2 ** 79), CW, 1))
        env[12] = (W, [], 0)
        tT = M2.linC2(K, tc, ht, 2)
        TT = T.cmulC(K, tT, tT)
        A = T.cadd(K, T.ccst(K, 1, 0), TT)
        g13 = T.cmulC(K, A, T.cadd(K, TT, W))
        g14 = T.cmulC(K, A, T.cadd(K, TT, T.csub(K, T.ccst(K, -1, 0), W)))
        if not (RR.sqrtOK(K, g13) and RR.sqrtOK(K, g14)):
            return None
        env[13] = (RR.csqrt(K, g13), [], 0)
        env[14] = (RR.csqrt(K, g14), [], 0)
    if FRAME[0] == 'sd':
        # rotated records (SymTM.Mono4R.monoEnvF4R): inputs 0 / 1 = s - d / s + d of the two parameter TMs (plain chart only)
        p0, p1 = env[0][0], env[1][0]
        env[0] = (T.csub(K, p0, p1), [], 0)
        env[1] = (T.cadd(K, p0, p1), [], 0)
    return env


def cell_check(K, d, D, box, ks, huge, prog, regOf, outs, need, tcell):
    o = [box[0][0] - D['pc'][0], box[0][1] - D['pc'][1]]
    hb = [box[1][0], box[1][1]]
    O = X.AffOps(K, M2.radM2(K, d))
    env = env3(K, d, o, hb, ks, tcell)
    if env is None:
        return False, float('inf')
    regs1, f1 = X.akvalues(O, env, M1.frontM(huge))
    env2 = [X.tget(O, regs1, r) for r in M1.outsM(huge)[:24]]
    regs2, f2 = X.akvalues(O, env2, prog)
    if not (f1 and f2):
        return False, float('inf')
    rl = {}
    for s_ in need:
        hd = M2.hull_data2(K, O.collapse(X.tget(O, regs2, regOf[s_])))
        lit = M2.lit_of2(K.S, s_, (regOf[s_],) + tuple(hd))
        rl[s_] = CK.RL(lit[1][0], lit[2][0], 80, lit[1][1], lit[2][1])
    br = CK.chk_all_branches(80, rl, outs, 10000, tcell[1], 1024)
    worst = max((v[1] if v[1] is not None else float('inf')) for v in br.values())
    return all(v[0] for v in br.values()), worst


def tree_for(K, d, D, ks, huge, prog, regOf, outs, need, tcell, maxd, stats, maxevals):
    def rec(box, depth):
        if stats['evals'] >= maxevals:
            return 'FAIL'
        stats['evals'] += 1
        ok, worst = cell_check(K, d, D, box, ks, huge, prog, regOf, outs, need, tcell)
        if ok:
            stats['leaves'] += 1
            stats['worst'] = max(stats['worst'], worst)
            stats['maxd'] = max(stats['maxd'], depth)
            return 'lf'
        if depth >= maxd:
            return 'FAIL'
        L, R = EH.halves(box, 0)
        LL, LR = EH.halves(L, 1)
        RL_, RR_ = EH.halves(R, 1)
        return [0, [1, rec(LL, depth + 1), rec(LR, depth + 1)], [1, rec(RL_, depth + 1), rec(RR_, depth + 1)]]
    return rec(([D['pc'][0], D['pc'][1]], [D['h'][0], D['h'][1]]), 0)


def has_fail(tr):
    if tr == 'FAIL':
        return True
    if tr == 'lf':
        return False
    return has_fail(tr[1]) or has_fail(tr[2])


def main():
    a = sys.argv[1:]
    lifts, outp, pj = a[0], a[1], a[2]
    tcells = [tuple(int(v) for v in x.split(':')) for x in a[3].split(',')]
    maxd, S, W, G = int(a[4]), int(a[5]), int(a[6]), int(a[7])
    shard, nsh = (int(a[8].split('/')[0]), int(a[8].split('/')[1])) if len(a) > 8 else (0, 1)
    maxevals = int(a[9]) if len(a) > 9 else 2000
    LABELS[0] = len(a) > 10 and a[10] == 'labels'
    K = T.mk_kit(G, S, W)
    pr = json.load(open(pj))
    prog, regOf = GC.kc_compile([(s['kind'], s['x']) for s in pr['steps']])
    outs = {k: int(v) for k, v in pr['outputs'].items()}
    need = sorted(set(outs[n + '_' + b] for b in CK.BRANCHES for n in ('Z', 'Y11', 'N10', 'N00', 'BD')) | {outs['Dc'], outs['msum']})
    R5.use_prog(JK + 'r5hkprog_V1.json', R5.LAY5, 94)
    HM.RCP2 = True
    steps_hk = HM.r3_steps()
    done = set()
    try:
        for ln in open(outp):
            r = json.loads(ln)
            done.add((r['path'], r['idx'], r['sigma']))
    except FileNotFoundError:
        pass
    out = open(outp, 'a')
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
            cache[path] = [json.loads(x) for x in open(path)]
        dd = cache[path][idx]
        huge = dd.get('chart', 'plain') == 'huge'
        D = TP.record(dd, bool(sigma), False)
        d = dict(pc=list(D['pc']), h=list(D['h']), rR=list(D['rR']), rI=list(D['rI']),
                 P=[[(a_, b_, v) for (a_, b_), v in D['P'][j].items()] for j in range(12)])
        per = PV.rec_stage1(D, huge, steps_hk, 4)
        kslist = ([per[3]] if per is not None else []) + [[2 ** (80 - e) for e in esc] for esc in PV.ESC]
        row = dict(path=path, idx=idx, sigma=sigma, huge=huge, tcells=[], S=S, W=W, maxd=maxd, G=G)
        status = 'pass'
        for tcell in tcells:
            best = None
            for ks in kslist[:2]:
                stats = dict(evals=0, leaves=0, worst=0.0, maxd=0)
                try:
                    tr = tree_for(K, d, D, ks, huge, prog, regOf, outs, need, tcell, maxd, stats, maxevals)
                except Exception as ex:  # noqa: BLE001
                    tr = 'FAIL'
                    stats['err'] = repr(ex)[:120]
                cand = dict(t='%d:%d' % tcell, ok=not has_fail(tr), tree=tr, esc=[80 - int(math.log2(x)) for x in ks], **stats)
                if best is None or (cand['ok'] and not best['ok']):
                    best = cand
                if cand['ok']:
                    break
            row['tcells'].append(best)
            if not best['ok']:
                status = 'fail'
        row['status'] = status
        row['secs'] = round(time.time() - t0, 1)
        out.write(json.dumps(row) + '\n')
        out.flush()
        print('%s:%d:%d %s %s (%.1f s)' % (path.split('/')[-1], idx, sigma, status,
                                           ' '.join('%s:%s/%d/%d' % (c['t'], 'ok' if c['ok'] else 'F', c['leaves'], c['evals']) for c in row['tcells']),
                                           time.time() - t0), flush=True)
    out.close()


if __name__ == '__main__':
    main()
