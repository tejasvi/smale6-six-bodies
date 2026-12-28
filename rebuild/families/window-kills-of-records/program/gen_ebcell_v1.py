#!/usr/bin/env python3
"""gen_ebcell_v1.py:
    ('v', i); ce trees post-order; cst c -> ('d', c 2^80, 0, 80); craw re im -> ('d', re, im, 80); var j -> no instruction (register m j);
    rest rdR ks (t = the full rest1 ball), plain front) on one uniform cell, hull data hs2 at the registers of the program's outputs;
(c) Lean module EB2Cell.<NAME>: recP, cellP, hs2P, hlP (2^80 literals), hwP (wfProg by decide +kernel), cok (monoStage1B2 ... = true by
    decide +kernel), hlitP, s1 (SymTM.MonoS2.stage1Sound_aff2 -> HVRK.R5S4.Stage1Sound); kit MixTMKitsS128W1024.K2 (+ K2_lok).
usage: gen_ebcell_v1.py PROGJSON RECFILE IDX SIGMA DEPTH CELLIDX ESC OUTDIR NAME"""
import json
import math
import os
import sys
import time

sys.set_int_max_str_digits(0)
import ts_prod_v9 as PV  # noqa: E402
import mixtm4_twin_v1 as T  # noqa: E402
import symtm_exact_v1 as X  # noqa: E402
import symtm_mono_v1 as M1  # noqa: E402
import symtm_mono_v2 as M2  # noqa: E402
import eblab_chkR_v1 as CK  # noqa: E402

TP, EH = PV.TP, PV.EH
SC80 = 2 ** 80
KIT, KLOK = 'MixTMKitsS128W1024.K2', 'MixTMKitsS128W1024.K2_lok'
PSL = None  # set per module: EB2Cell.<NAME>.prog = JK2KG.EBT2V1.rootProg ++ EBLab.TPMono.tailSteps (= EBLab.TPMono.rootProg by rfl)
IMPORTS = ['SymTMMonoStage1V2', 'HVRK.HvDeadR5V2', 'JK2KGEBT2ProgV1', 'EBLab.TailProgMonoV1', 'MixTMKitsS128W1024V1', 'MixTMKitLokS128W1024V1']
OPENS = 'open HA1.GK HA1.GK.TM2 L8B.F1.Iv MinkALeaf RCF2 HVRK.HT HVRK.HC HVRK.TS HVRK.HD HVRK.R5C HVRK.R5D'


def kc_compile(steps, n0=24):
    """steps: list of (kind, x) with kind ce / rcp / sqrt; returns (prog, regOf dict slot -> register)"""
    prog = [('v', i) for i in range(n0)]
    m = {i: i for i in range(n0)}

    def ce(e):
        op = e[0]
        if op == 'var':
            return m[e[1]]
        if op == 'cst':
            prog.append(('d', int(e[1]) * SC80, 0, 80))
            return len(prog) - 1
        if op in ('craw', 'cstq'):
            prog.append(('d', int(e[1]), int(e[2]), 80))
            return len(prog) - 1
        if op in ('neg', 'conj'):
            r = ce(e[1])
            prog.append(('n' if op == 'neg' else 'j', r))
            return len(prog) - 1
        rx = ce(e[1])
        ry = ce(e[2])
        prog.append(({'add': 'a', 'sub': 's', 'mul': 'm'}[op], rx, ry))
        return len(prog) - 1
    n = n0
    for kind, x in steps:
        if kind == 'ce':
            m[n] = ce(x)
        elif kind == 'rcp':
            prog.append(('i', m[x]))
            m[n] = len(prog) - 1
        elif kind == 'sqrt':
            prog.append(('r', m[x]))
            m[n] = len(prog) - 1
        else:
            raise ValueError(kind)
        n += 1
    return prog, m


def validate_compiler():
    r5 = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'r5hkprog_V1.json')))
    steps = [(s['kind'], s['x']) for s in r5['steps']]
    prog, m = kc_compile(steps)
    ref = json.load(open((__import__('os').path.dirname(__import__('os').path.abspath(__file__)) + '/r5hkw_kins_v1.json')))
    rp = [tuple(x) for x in ref['prog']]
    nmis = 0
    first = None
    for i, ins in enumerate(prog):
        if i >= len(rp) or tuple(rp[i]) != ins:
            nmis += 1
            if first is None:
                first = (i, ins, rp[i] if i < len(rp) else None)
    regmis = sum(1 for k in range(min(94, 24 + len(steps))) if ref['regOf'][k] != m[k])
    print('COMPILER CHECK vs Lean-printed r5hkw (R5hk part, %d instrs; Lean prog %d incl. W): instruction mismatches %d (first %s); regOf '
          'mismatches %d / %d' % (len(prog), len(rp), nmis, first, regmis, min(94, 24 + len(steps))), flush=True)
    return nmis == 0 and regmis == 0


def main():
    a = sys.argv[1:]
    pj, recf, idx, sigma, depth, cidx, esc, outdir, name = a[0], a[1], int(a[2]), int(a[3]), int(a[4]), int(a[5]), [int(x) for x in a[6].split(',')], a[7], a[8]
    t0 = time.time()
    ok = validate_compiler()
    pr = json.load(open(pj))
    steps = [(s['kind'], s['x']) for s in pr['steps']]
    prog, m = kc_compile(steps)
    outs = {k: int(v) for k, v in pr['outputs'].items()}
    print('monoB compiled: %d instructions (%d steps), kinds %s' % (len(prog), len(steps),
          {k: sum(1 for p in prog if p[0] == k) for k in sorted(set(p[0] for p in prog))}), flush=True)
    with open(os.path.join(outdir, name + '_kins.json'), 'w') as fo:
        json.dump(dict(source='gen_ebcell_v1.kc_compile (mirror of JK2KG.KC.compileProg) on %s' % pj, prog=[list(p) for p in prog],
                       regOf=[m[k] for k in range(24 + len(steps))]), fo)
    with open(recf) as fh:
        for i, ln in enumerate(fh):
            if i == idx:
                dd = json.loads(ln)
                break
    huge = dd.get('chart', 'plain') == 'huge'
    assert not huge
    D = TP.record(dd, bool(sigma), False)
    d = dict(pc=list(D['pc']), h=list(D['h']), rR=list(D['rR']), rI=list(D['rI']),
             P=[[(a_, b_, v) for (a_, b_), v in D['P'][k].items()] for k in range(12)])
    cells = []
    EH.leaves(EH.uniform_tree(2 * depth), ([D['pc'][0], D['pc'][1]], [D['h'][0], D['h'][1]]), cells)
    cb = cells[cidx]
    o = [cb[0][0] - D['pc'][0], cb[0][1] - D['pc'][1]]
    hb = [cb[1][0], cb[1][1]]
    ks = [2 ** (80 - e) for e in esc]
    K = T.mk_kit(2, 128, 1024)
    O = X.AffOps(K, M2.radM2(K, d))
    env = M2.monoEnv2(K, d, o, hb, ks)
    regs1, f1 = X.akvalues(O, env, M1.frontM(False))
    env2 = [X.tget(O, regs1, r) for r in M1.outsM(False)[:24]]
    regs2, f2 = X.akvalues(O, env2, prog)
    print('twin: flags front %s prog %s (%.1f s)' % (f1, f2, time.time() - t0), flush=True)
    slots = sorted(set(outs.values()))
    hs2 = []
    lits = {}
    for s_ in slots:
        r = m[s_]
        hd = (r,) + tuple(M2.hull_data2(K, O.collapse(X.tget(O, regs2, r))))
        hs2.append(hd)
        lits[s_] = M2.lit_of2(K.S, s_, hd)
    rl = {s_: CK.RL(lits[s_][1][0], lits[s_][2][0], 80, lits[s_][1][1], lits[s_][2][1]) for s_ in slots}
    br = CK.chk_all_branches(80, rl, outs, 10000, 240, 1024)
    print('chkR (t up to 15/64) on this cell: %d / 12 branches pass; worst %s' % (sum(1 for v in br.values() if v[0]),
          max((v[1] if v[1] is not None else float('inf')) for v in br.values())), flush=True)
    # Lean module
    out = []
    w = out.append
    for im in IMPORTS:
        w('import %s' % im)
    w('')
    w('set_option autoImplicit false')
    w('set_option maxRecDepth 200000')
    w('set_option maxHeartbeats 0')
    w('')
    w('/-! EB2Cell.%s (generated by py/gen_ebcell_v1.py): ONE monoB E_B cell (EBLab.TPMono.rootProg, 674 steps) on the'
      % name)
    w('affine Mono front (SymTM.MonoS2.monoStage1B2, complex radius symbols, kit MixTMKitsS128W1024.K2), record %s line %d sigma %d,'
      % (os.path.basename(recf), idx, sigma))
    w('depth %d cell %d, KG exponents %s. Purpose: Lean cost per cell (decide +kernel). -/' % (depth, cidx, esc))
    w('')
    w(OPENS)
    w('')
    w('namespace EB2Cell.%s' % name)
    PSL = 'EB2Cell.%s.prog' % name
    w('/-- the monoB program (= EBLab.TPMono.rootProg, RootMonoV1, by rfl) without importing EBLab.AsmMonoV1 -/')
    w('def prog : List Step := JK2KG.EBT2V1.rootProg ++ EBLab.TPMono.tailSteps')
    w('theorem hwP : JK2KG.KC.wfProg %s = true := by decide +kernel' % PSL)
    PV.rec_lean(w, 'recP', dd)
    sig = 'true' if sigma else 'false'
    dl = '(dL recP %s false)' % sig
    w('noncomputable def cellP : BoxL := %s' % EH.box_lean(cb))
    w('noncomputable def hs2P : List MixTMS.HullD := %s' % EH.lst(['(%d, %s, %s, %d, %d, %d)' % (h[0], EH.il(h[1]), EH.il(h[2]), h[3], h[4], h[5])
                                                                    for h in hs2]))
    w('noncomputable def hlP : List (Nat × (Int × Int) × (Int × Int)) := %s' % EH.lst(
        ['((%d : Nat), (%s, %s), (%s, %s))' % (s_, EH.il(lits[s_][1][0]), EH.il(lits[s_][1][1]), EH.il(lits[s_][2][0]), EH.il(lits[s_][2][1]))
         for s_ in slots]))
    w('theorem hlitP : ∀ x ∈ hlP, x.1 < 24 + %s.length ∧ ∃ dd ∈ hs2P, dd.1 = JK2KG.KC.regOf %s x.1 ∧' % (PSL, PSL))
    w('    SymTM.MonoS2.LitOfDM2 %s.S dd x := by' % KIT)
    w('  unfold SymTM.MonoS2.LitOfDM2; decide +kernel')
    w('theorem cok : SymTM.MonoS2.monoStage1B2 %s %s %s false %s cellP (%d, %d, %d) [] hs2P = true := by decide +kernel' % (
        (KIT, KLOK, PSL, dl) + tuple(ks)))
    w('theorem s1 : HVRK.R5S4.Stage1Sound %s false %s cellP hlP (%d, %d, %d) :=' % ((PSL, dl) + tuple(ks)))
    w('  SymTM.MonoS2.stage1Sound_aff2 %s %s %s hwP false %s cellP hlP (%d, %d, %d) [] hs2P cok hlitP' % ((KIT, KLOK, PSL, dl) + tuple(ks)))
    w('end EB2Cell.%s' % name)
    w('')
    w('#print axioms EB2Cell.%s.s1' % name)
    os.makedirs(os.path.join(outdir, 'EB2Cell'), exist_ok=True)
    open(os.path.join(outdir, 'EB2Cell', name + '.lean'), 'w').write('\n'.join(out) + '\n')
    print('wrote %s (compiler check %s, flags %s/%s, %.1f s)' % (os.path.join(outdir, 'EB2Cell', name + '.lean'), ok, f1, f2, time.time() - t0),
          flush=True)


if __name__ == '__main__':
    main()
