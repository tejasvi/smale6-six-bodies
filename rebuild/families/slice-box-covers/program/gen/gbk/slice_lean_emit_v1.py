import os, sys, hashlib, importlib.util
HERE = os.path.dirname(os.path.abspath(__file__))

def _load(name, fn):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, fn))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m
SS = _load('slice_spec_v2', 'slice_spec_v2.py')
IFACE = {'U': ['a1', 'a3', 'a3_2', 'a3_3', 'M', 'u', 'u2', 'u3', 'apu', 'apu2', 'apu3', 'apui', 'dX12_u', 'dX13_a', 'dX23_ua'], 'I': ['a1', 'a3', 'a3_2', 'a3_3', 'M', 'iu', 'iu2', 'iu3', 'ap1', 'ap1_2', 'ap1_3', 'ap1i', 'dX12', 'dX13_b', 'dX23_b']}
REP = {'U': 'R_pos_lo', 'I': 'R_pos_hi'}
MODE_OF = {c: 'I' if c in SS.LARGE_U else 'U' for c in SS.CHARTS}
LEAN_CHART = {'Cplx_pos': 'CplxPos', 'R_pos_hi': 'RPosHi', 'R_neg_inf': 'RNegInf', 'R_neg_mid': 'RNegMid', 'R_neg_hi': 'RNegHi', 'R_pos_lo': 'RPosLo'}
RP_I = 1168231104512
RQ3_N = 33554432000

def iface_nodes(mode, g):
    X = g['X']
    if mode == 'U':
        return {f: X[f] for f in IFACE['U']}
    m = {'a1': X['a1'].n, 'a3': X['a3'].n, 'a3_2': X['a3_2'].n, 'a3_3': X['a3_3'].n, 'M': X['M'].n, 'iu': g['iu'], 'iu2': g['iu2'], 'iu3': g['iu3'], 'ap1': g['ap1'], 'ap1_2': X['apu2'].n, 'ap1_3': X['apu3'].n, 'ap1i': g['ap1i'], 'dX12': X['dX12_u'].n, 'dX13_b': X['dX13_a'].n, 'dX23_b': X['dX23_ua'].n}
    return m

def deps(order, ops):
    d = {}
    for n in order:
        d[n.uid] = n.op in ops or any((d[a.uid] for a in n.args))
    return d
OPF = {'add': 'pAddT', 'sub': 'pSubT', 'mul': 'pMulT', 'sq': 'pSqT', 'pow3': 'pPow3T', 'pow5': 'pPow5T', 'neg': 'pNeg', 'mulI': 'pMulI', 'inv': 'pInvT', 'sqrtR': 'pSqrtT', 'cbrtR': 'pCbrtT'}

def op_expr(n, ref):
    if n.op == 'one':
        return 'pOne'
    if n.op == 'scale':
        return f'pScaleNat {n.k} {ref(n.args[0])}'
    f = OPF[n.op]
    return f + ' ' + ' '.join((ref(a) for a in n.args))

def emit_mode(mode, lines):
    chart = REP[mode]
    g, P, Q, out = SS.build_program(chart)
    roots = SS.roots_of(out)
    order = SS.topo(roots)
    inodes = iface_nodes(mode, g)
    iuid = {n.uid: f for f, n in inodes.items()}
    dPQ = deps(order, ('varP', 'inQ'))
    dQ = deps(order, ('inQ',))
    above = {}
    stack = list(roots)
    while stack:
        n = stack.pop()
        if n.uid in above or n.uid in iuid:
            continue
        above[n.uid] = n
        for a in n.args:
            stack.append(a)
    for n in above.values():
        assert n.op not in ('var0', 'var1'), ('non-interface use of a box variable', mode, n.op, n.name)
    ab = [n for n in order if n.uid in above]
    derived = [n for n in ab if not dPQ[n.uid] and n.op != 'one']
    ppart = [n for n in ab if dPQ[n.uid] and (not dQ[n.uid]) and (n.op != 'varP')]
    qpart = [n for n in ab if dQ[n.uid] and n.op != 'inQ']
    used_by = {}
    for n in ab:
        for a in n.args:
            used_by.setdefault(a.uid, set()).add(n.uid)
    pset = set((x.uid for x in ppart))
    qset = set((x.uid for x in qpart))
    dset = set((x.uid for x in derived))
    root_uids = set((r.uid for r in roots))
    d_fields = [n for n in derived if used_by.get(n.uid, set()) & (pset | qset) or n.uid in root_uids]
    p_fields = [n for n in ppart if used_by.get(n.uid, set()) & qset or n.uid in root_uids or n.uid == out['Q3'].uid]
    dname = {n.uid: f'd{n.uid}' for n in d_fields}
    pname = {n.uid: f'p{n.uid}' for n in p_fields}
    M = mode
    lines.append(f'/-- Interface geometry, mode {M} (fields as in slice_spec_v2 / {chart}). -/')
    lines.append(f'structure X{M} where')
    for f in IFACE[M]:
        lines.append(f'  {f} : TM2P')
    lines.append('  ok : Bool')
    lines.append('')
    lines.append(f'structure D{M} where')
    for n in d_fields:
        lines.append(f'  {dname[n.uid]} : TM2P  -- {n.name or n.op}')
    if not d_fields:
        lines.append('  dummy : TM2P')
    lines.append('')
    lines.append(f'structure P{M} where')
    lines.append('  P : TM2P')
    for n in p_fields:
        lines.append(f'  {pname[n.uid]} : TM2P  -- {n.name or n.op}')
    lines.append('')

    def ref_deriv(a):
        if a.uid in iuid:
            return f'x.{iuid[a.uid]}'
        if a.op == 'one':
            return 'pOne'
        return f'v{a.uid}'
    lines.append(f'def deriv{M} (x : X{M}) : D{M} :=')
    for n in derived:
        lines.append(f'  let v{n.uid} := {op_expr(n, ref_deriv)}')
    if d_fields:
        lines.append(f'  D{M}.mk ' + ' '.join((f'v{n.uid}' for n in d_fields)))
    else:
        lines.append(f'  D{M}.mk pOne')
    lines.append('')

    def ref_p(a):
        if a.uid in iuid:
            return f'x.{iuid[a.uid]}'
        if a.uid in dname:
            return f'd.{dname[a.uid]}'
        if a.op == 'varP':
            return 'P'
        if a.op == 'one':
            return 'pOne'
        return f'v{a.uid}'
    lines.append(f'def pPart{M} (x : X{M}) (d : D{M}) (P : TM2P) : P{M} :=')
    for n in ppart:
        lines.append(f'  let v{n.uid} := {op_expr(n, ref_p)}')
    lines.append(f'  P{M}.mk P ' + ' '.join((f'v{n.uid}' for n in p_fields)))
    lines.append('')

    def ref_q(a):
        if a.uid in iuid:
            return f'x.{iuid[a.uid]}'
        if a.uid in dname:
            return f'd.{dname[a.uid]}'
        if a.uid in pname:
            return f'p.{pname[a.uid]}'
        if a.op == 'varP':
            return 'p.P'
        if a.op == 'inQ':
            return 'Q'
        if a.op == 'one':
            return 'pOne'
        return f'v{a.uid}'
    lines.append(f'def checkBr{M} (x : X{M}) (d : D{M}) (p : P{M}) (Q : TM2P) (k : SKill) : Bool :=')
    for n in qpart:
        lines.append(f'  let v{n.uid} := {op_expr(n, ref_q)}')

    def seq(fs, xn, xe, yn, pad):
        s = []
        for f in fs:
            s += [f, f]
        s += [xn] * xe + [yn] * 5
        if pad is not None:
            s.append(pad)
        return s
    s12 = seq(out['MF12'], out['MX12'], 3, out['DY12'], out['PAD12'])
    s13 = seq(out['MF13'], out['MX13'], 3, out['DY13'], out['PAD13'])
    s23 = seq([out['Q23']], out['MX23'], 1, out['DY23'], out['PAD23'])
    allf = []
    for n in s12 + s13 + s23:
        if n.uid not in [m.uid for m in allf]:
            allf.append(n)
    okexpr = ' && '.join((f'({ref_q(n)}).ok' for n in allf))

    def lst(fn, s):
        return '[' + ', '.join((f'{fn} {ref_q(n)}' for n in s)) + ']'
    lines.append('  match k with')
    lines.append('  | SKill.lu =>')
    lines.append(f'    ({okexpr}) &&')
    lines.append(f"    (let L12 := prodLoN {lst('pLo', s12)}")
    lines.append(f"     let U12 := prodHiN {lst('pHi', s12)}")
    lines.append(f"     let L13 := prodLoN {lst('pLo', s13)}")
    lines.append(f"     let U13 := prodHiN {lst('pHi', s13)}")
    lines.append(f"     let L23 := prodLoN {lst('pLo', s23)}")
    lines.append(f"     let U23 := prodHiN {lst('pHi', s23)}")
    lines.append('     decide (U12 < L13) || decide (U13 < L12) || decide (U12 < L23) || decide (U23 < L12) || decide (U13 < L23) || decide (U23 < L13))')
    lines.append(f"  | SKill.f13 => pNz {ref_q(out['F13'])}")
    lines.append(f"  | SKill.f23 => pNz {ref_q(out['F23'])}")
    lines.append(f"  | SKill.f1323 => pNz {ref_q(out['F1323'])}")
    lines.append(f"  | SKill.pre w0 w1 w2 w3 => pPrecond4D {ref_q(out['F13'])} {ref_q(out['F23'])} w0 w1 w2 w3")
    lam = ref_q(out['lam2'])
    lines.append(f'  | SKill.lam => ({lam}).ok && (decide (pImLo {lam} > 0) || decide (pImHi {lam} < 0) || decide (pReHi {lam} <= 0))')
    lines.append('')
    q3f = pname[out['Q3'].uid]
    lines.append(f'def checkTree{M} (geo : Int -> Int -> Int -> Int -> X{M}) (alo ahi slo shi rlo rhi ilo ihi : Int)')
    lines.append(f'    (gOpt : Option (Prod X{M} D{M})) (qOpt : Option (Prod (Prod Int Int) Nat)) : STree -> Bool')
    G = f'(match gOpt with | some gg => gg | none => (let x0 := geo alo ahi slo shi; (x0, deriv{M} x0)))'
    lines.append('  | STree.outDisk => outsideDisk rlo rhi ilo ihi RP_I')
    lines.append('  | STree.outQ0 =>')
    lines.append(f'    let g := {G}')
    lines.append('    if !g.1.ok then false')
    lines.append('    else')
    lines.append(f'      let p := pPart{M} g.1 g.2 (pVarP rlo rhi ilo ihi)')
    lines.append(f'      p.{q3f}.ok && decide (pHi p.{q3f} <= RQ3_N)')
    lines.append('  | STree.geomB t =>')
    lines.append('    let x0 := geo alo ahi slo shi')
    lines.append(f'    if !x0.ok then false else checkTree{M} geo alo ahi slo shi rlo rhi ilo ihi (some (x0, deriv{M} x0)) qOpt t')
    lines.append('  | STree.split ax tL tR =>')
    lines.append('    if ax == 0 then')
    lines.append('      let mid := (alo + ahi) / 2')
    lines.append(f'      checkTree{M} geo alo mid slo shi rlo rhi ilo ihi none qOpt tL && checkTree{M} geo mid ahi slo shi rlo rhi ilo ihi none qOpt tR')
    lines.append('    else if ax == 1 then')
    lines.append('      let mid := (slo + shi) / 2')
    lines.append(f'      checkTree{M} geo alo ahi slo mid rlo rhi ilo ihi none qOpt tL && checkTree{M} geo alo ahi mid shi rlo rhi ilo ihi none qOpt tR')
    lines.append('    else if ax == 2 then')
    lines.append('      let mid := (rlo + rhi) / 2')
    lines.append(f'      checkTree{M} geo alo ahi slo shi rlo mid ilo ihi gOpt qOpt tL && checkTree{M} geo alo ahi slo shi mid rhi ilo ihi gOpt qOpt tR')
    lines.append('    else if ax == 3 then')
    lines.append('      let mid := (ilo + ihi) / 2')
    lines.append(f'      checkTree{M} geo alo ahi slo shi rlo rhi ilo mid gOpt qOpt tL && checkTree{M} geo alo ahi slo shi rlo rhi mid ihi gOpt qOpt tR')
    lines.append('    else false')
    lines.append('  | STree.branch3 q0r q0i Y0r Y0i t0 t1 t2 =>')
    lines.append(f'    let g := {G}')
    lines.append('    if !g.1.ok then false')
    lines.append('    else')
    lines.append(f'      let p := pPart{M} g.1 g.2 (pVarP rlo rhi ilo ihi)')
    lines.append(f'      let cp := cbrtCert p.{q3f} q0r q0i Y0r Y0i')
    lines.append('      if !cp.2 then false')
    lines.append('      else')
    lines.append('        let r0 := cp.1; let r1 := pTighten (pMulW3 r0); let r2 := pTighten (pMulW3Sq r0)')
    lines.append('        if !(r1.ok && r2.ok) then false')
    lines.append('        else')
    lines.append(f'          checkTree{M} geo alo ahi slo shi rlo rhi ilo ihi (some g) (some (qBallOf r0)) t0 &&')
    lines.append(f'          checkTree{M} geo alo ahi slo shi rlo rhi ilo ihi (some g) (some (qBallOf r1)) t1 &&')
    lines.append(f'          checkTree{M} geo alo ahi slo shi rlo rhi ilo ihi (some g) (some (qBallOf r2)) t2')
    lines.append('  | STree.stepQ q0r q0i Y0r Y0i t =>')
    lines.append('    match qOpt with')
    lines.append('    | none => false')
    lines.append('    | some qp =>')
    lines.append(f'      let g := {G}')
    lines.append('      if !g.1.ok then false')
    lines.append('      else')
    lines.append(f'        let p := pPart{M} g.1 g.2 (pVarP rlo rhi ilo ihi)')
    lines.append(f'        let cp := cbrtCert p.{q3f} q0r q0i Y0r Y0i')
    lines.append('        if !(cp.2 && excludesOtherTwo cp.1 qp) then false')
    lines.append(f'        else checkTree{M} geo alo ahi slo shi rlo rhi ilo ihi (some g) (some (qBallOf cp.1)) t')
    lines.append('  | STree.leafAll3 q0r q0i Y0r Y0i k0 k1 k2 =>')
    lines.append(f'    let g := {G}')
    lines.append('    if !g.1.ok then false')
    lines.append('    else')
    lines.append(f'      let p := pPart{M} g.1 g.2 (pVarP rlo rhi ilo ihi)')
    lines.append(f'      let cp := cbrtCert p.{q3f} q0r q0i Y0r Y0i')
    lines.append('      if !cp.2 then false')
    lines.append('      else')
    lines.append('        let r0 := cp.1')
    lines.append(f'        checkBr{M} g.1 g.2 p r0 k0 && checkBr{M} g.1 g.2 p (pTighten (pMulW3 r0)) k1 &&')
    lines.append(f'        checkBr{M} g.1 g.2 p (pTighten (pMulW3Sq r0)) k2')
    lines.append('  | STree.leafBr q0r q0i Y0r Y0i k =>')
    lines.append('    match qOpt with')
    lines.append('    | none => false')
    lines.append('    | some qp =>')
    lines.append(f'      let g := {G}')
    lines.append('      if !g.1.ok then false')
    lines.append('      else')
    lines.append(f'        let p := pPart{M} g.1 g.2 (pVarP rlo rhi ilo ihi)')
    lines.append(f'        let cp := cbrtCert p.{q3f} q0r q0i Y0r Y0i')
    lines.append('        if !(cp.2 && excludesOtherTwo cp.1 qp) then false')
    lines.append(f'        else checkBr{M} g.1 g.2 p cp.1 k')
    lines.append('  | STree.leafDisk rq k =>')
    lines.append(f'    let g := {G}')
    lines.append('    if !g.1.ok then false')
    lines.append('    else')
    lines.append(f'      let p := pPart{M} g.1 g.2 (pVarP rlo rhi ilo ihi)')
    lines.append(f'      p.{q3f}.ok && decide (pHi p.{q3f} * SCALE * SCALE <= rq * rq * rq) && checkBr{M} g.1 g.2 p (pBall rq) k')
    lines.append('')
    return dict(chart=chart, nderived=len(derived), nppart=len(ppart), nqpart=len(qpart), d_fields=len(d_fields), p_fields=len(p_fields), q3field=q3f)

def emit_chart(chart, lines):
    mode = MODE_OF[chart]
    g, P, Q, out = SS.build_program(chart)
    inodes = iface_nodes(mode, g)
    order = SS.topo(list(inodes.values()))
    name = {}

    def ref(a):
        if a.op == 'var0':
            return 'a1v'
        if a.op == 'var1':
            return 'sv'
        if a.op == 'one':
            return 'pOne'
        return f'g{a.uid}'
    lc = LEAN_CHART[chart]
    lines.append(f'def geom_{lc} (alo ahi slo shi : Int) : X{mode} :=')
    lines.append('  let a1v := pVarA alo ahi')
    lines.append('  let sv := pVarS slo shi')
    body = [n for n in order if n.op not in ('var0', 'var1', 'one')]
    for n in body:
        lines.append(f'  let g{n.uid} := {op_expr(n, ref)}')
    fields = [ref(inodes[f]) for f in IFACE[mode]]
    okx = ' && '.join((f'({x}).ok' for x in dict.fromkeys(fields)))
    lines.append(f'  X{mode}.mk ' + ' '.join(fields) + f' ({okx})')
    lines.append('')
    lines.append(f'def checkTree_{lc} (alo ahi slo shi rlo rhi ilo ihi : Int) (t : STree) : Bool :=')
    lines.append(f'  checkTree{mode} geom_{lc} alo ahi slo shi rlo rhi ilo ihi none none t')
    lines.append('')
    lines.append(f'def BoxClosed_{lc} (alo ahi slo shi rlo rhi ilo ihi : Int) : Prop :=')
    lines.append(f'  Exists (fun t : STree => checkTree_{lc} alo ahi slo shi rlo rhi ilo ihi t = true)')
    lines.append('')
    return len(body)
HEADER = ''
