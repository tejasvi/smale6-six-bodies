#!/usr/bin/env python3
"""line_c.py: the Lean text of ONE module of a line, a piece of a curve of solutions of the eleven equations of a chart.
A line has centre X + V s + W s^2 (whole numbers in units of 2^-256), half length tauN / 2^34 and radii rt * 2^s_exp. The text holds Taylor models
(coefficient balls with whole numbers) of the equations and of their partial derivatives along the line, computed as the kernel computes them.
Modules of a line: Tbl, TblChk (powers of the centre), V<k> (equation k), D<k>g<p> (partial derivatives of equation k), BoxK, B<k>g<p> (bounds over
the box), and the last one that joins them."""
import math

import taylor as W

HDR_OPTS = ['set_option autoImplicit false', 'set_option Elab.async false', 'set_option maxRecDepth 100000',
            'set_option maxHeartbeats 0']
OPENS = 'open L8B.K5G L8B.ChKey L8B.CountLe C127Asm.HULit HUTM'


class Found(Exception):
    pass


def seg_slices(row, a0, a1, j, m):
    """slices (relative start, length) of row[a0:a1] holding m terms each (j None) or m terms with digit j > 0; last slice to the end"""
    L = a1 - a0
    cuts = [0]; cnt = 0
    for idx in range(a0, a1):
        if j is None or W.dig(row[idx][0], j) > 0:
            cnt += 1
            if cnt == m:
                cuts.append(idx - a0 + 1); cnt = 0
    if cuts[-1] != L:
        cuts.append(L)
    if len(cuts) == 1:
        cuts.append(L)
    return [(cuts[q], cuts[q + 1] - cuts[q]) for q in range(len(cuts) - 1)]


def module(want, tb, tube_name, TAG, NAME, rows, SEGS, st):
    """the text of the module want; tb: the data of the line; st: the wording of the package (settings in write_one.py)"""
    try:
        lines(want, tb, tube_name, TAG, NAME, rows, SEGS, st)
    except Found as e:
        return e.args[0]
    raise SystemExit('no such module: ' + want)


def lines(want, tb, tube_name, TAG, NAME, rows, SEGS, st):
    MV, MD, MB, DBUD, BBUD = 6, 8, 32, 700, 600
    DV, DJ = tb.get('more', (1, 1))            # orders that are kept inside, beyond those of the result
    P, SUF, MK, SP, D = st['prefix'], st['suffix'], st['maker'], st['space'], st['depth']
    RS, ROW, ROWS, RSM = st['segments'], st['row'], st['rows'], st['segment_modules']

    def write_mod(name, ls):
        if name == want:
            raise Found('\n'.join(ls))
    KV, KJ = int(tb['KV']), int(tb['KJ']); nV, nJ = KV + 1 + DV, KJ + 1 + DJ; nVt, nJt = KV + 1, KJ + 1
    emN, tauN = int(tb['em_n']), int(tb['tau_n'])
    sE = [int(v) for v in tb['s_exp']]; rM, rE = int(tb['rt_m']), int(tb['rt_exp'])
    X = [(int(v[0]), int(v[1])) for v in tb['Xm']]; V = [(int(v[0]), int(v[1])) for v in tb['Vm']]
    Wq = [(int(v[0]), int(v[1])) for v in tb['Wm']]
    Ltp = max(2 * max(nV, nJ), 3)   # v6/v3 fix: point lines (orders 0/0, nV = nJ = 1) have bases of length 3 (X, V, W): TpOK needs >= 3 entries
    tp = [W.ONEN if k == 0 else -((-(W.ONEN * tauN ** k)) // (2 ** (34 * k))) for k in range(Ltp)]
    for k in range(Ltp):
        assert 2 ** 256 * tauN ** k <= tp[k] * 2 ** (34 * k)
    bsL = []
    for i in range(11):
        bsL.append([W.mkm((X[i][0], X[i][1], 0)), W.mkm((V[i][0], V[i][1], 0)), W.mkm((Wq[i][0], Wq[i][1], 0))])
    bsL.append([W.mkm((emN * 2 ** 222, 0, 0)), W.mkm((W.ONEN, 0, 0))])

    def table(n):
        tbl = []
        for i in range(12):
            base = W.trunc(n, tp, bsL[i]); row = [W.ONE_TM]
            for a in range(D):
                row.append(W.tm_mul(n, tp, row[-1], base))
            tbl.append(row)
        return tbl
    tblV, tblJ = table(nV), table(nJ)
    NS = f'{SP}{TAG}'
    pre = f'{P}{TAG}'

    def header(imports, title, ns=True):
        h = [f'import {m}' for m in imports] + [''] + HDR_OPTS + ['', f'/-! # {title} -/', '']
        h += ([f'namespace {NS}', OPENS, ''] if ns else [OPENS, ''])
        return h

    def lit_cbm_list(bs):
        return '[' + ', '.join(W.lit_cbm(x) for x in bs) + ']'

    def lit_tbl(tbl):
        return '[' + ', '.join('[' + ', '.join(W.lit_tm(T) for T in row) + ']' for row in tbl) + ']'
    # --- table modules ---
    T1 = header(['HUTMSeg_race147i_v1'], f'{pre}Tbl{SUF} ({MK}): constants and power tables of line {TAG} ({tube_name}), internal coefficient counts nV {nV} / nJ {nJ}, interface orders KV {KV} / KJ {KJ}')
    T1 += [f'def tauN : Nat := {tauN}', f'noncomputable def tau : ℝ := (tauN : ℝ) / 2 ^ 34', f'def nV : Nat := {nV}', f'def nJ : Nat := {nJ}',
           'def tp : List Nat := [' + ', '.join(str(v) for v in tp) + ']',
           'def bsL : List (List CBm) := [' + ', '.join(lit_cbm_list(b) for b in bsL) + ']',
           'def baseV (i : Fin 12) : TM := trunc nV tp (bsL.getD i [])',
           'def baseJ (i : Fin 12) : TM := trunc nJ tp (bsL.getD i [])',
           'noncomputable def xpt (s : ℝ) : Fin 12 → ℂ := fun i => pev ((bsL.getD i []).map fun x => x.b.cen) s',
           'def tblV : List (List TM) := ' + lit_tbl(tblV),
           'def tblJ : List (List TM) := ' + lit_tbl(tblJ)] + ['', f'end {NS}', '']
    write_mod(f'{pre}Tbl{SUF}', T1)
    T2 = header([f'{pre}Tbl{SUF}'], f'{pre}TblChk{SUF} ({MK}): TblOK of the two tables of line {TAG}')
    T2 += ['theorem tauOK : (0 : ℝ) ≤ tau := by unfold tau; positivity',
           f'theorem tpOK : TpOK tp tau {Ltp} := tpOK_of_nat tp tauN {Ltp} (by decide)',
           'theorem magsOK : ∀ i : Fin 12, ∀ x ∈ bsL.getD i [], x.b.mag ≤ x.m := by decide +kernel', '']
    for nm, n in (('V', 'nV'), ('J', 'nJ')):
        T2 += [f'theorem hbase{nm} : ∀ i : Fin 12, (base{nm} i).c.length ≤ {n} ∧ TMEncl (base{nm} i) tau (fun t => xpt t i) := by',
               '  intro i',
               f'  refine ⟨trunc_length _ _ _, encl_base (bsL.getD i []) tauOK (tpOK_le tpOK ?_) (magsOK i)⟩',
               '  fin_cases i <;> decide',
               f'theorem h0{nm} : ∀ i : Fin 12, tmsub oneTM (tent tbl{nm} i 0) = true ∧ (tent tbl{nm} i 0).c.length ≤ {n} := by decide +kernel']
        for i in range(12):
            T2.append(f'theorem hs{nm}_{i} : ∀ a, a < {D} → tmsub (TM.mul {n} tp (tent tbl{nm} {i} a) (base{nm} {i})) (tent tbl{nm} {i} (a + 1)) = true ∧ (tent tbl{nm} {i} (a + 1)).c.length ≤ {n} := by decide +kernel')
        T2 += [f'theorem hstep{nm} : ∀ i : Fin 12, ∀ a, a < {D} → tmsub (TM.mul {n} tp (tent tbl{nm} i a) (base{nm} i)) (tent tbl{nm} i (a + 1)) = true ∧ (tent tbl{nm} i (a + 1)).c.length ≤ {n} := by',
               '  intro i', '  fin_cases i'] + [f'  · exact hs{nm}_{i}' for i in range(12)]
        T2 += [f'theorem tpOK{nm} : TpOK tp tau (2 * {n}) := tpOK_le tpOK (by decide)',
               f'theorem tblOK{nm} : TblOK {n} tau tbl{nm} xpt {D} := tblOK_of_checks tauOK tpOK{nm} base{nm} hbase{nm} h0{nm} hstep{nm}', '']
    T2 += [f'end {NS}', '', f'#print axioms {NS}.tblOKV', f'#print axioms {NS}.tblOKJ', '']
    write_mod(f'{pre}TblChk{SUF}', T2)

    def concat_expr(k):
        segs = SEGS[k]
        e = f'{RS}.sg{k}_{len(segs) - 1}'
        for g in reversed(range(len(segs) - 1)):
            e = f'{RS}.sg{k}_{g} ++ ({e})'
        return e

    def slices_list(terms, j, m):
        """(start, length) slices of a term list: m terms each (j None) or m terms with digit j > 0; [] for an empty list"""
        L = len(terms)
        if L == 0:
            return []
        cuts = [0]; cnt = 0
        for idx in range(L):
            if j is None or W.dig(terms[idx][0], j) > 0:
                cnt += 1
                if cnt == m:
                    cuts.append(idx + 1); cnt = 0
        if cuts[-1] != L:
            cuts.append(L)
        return [(cuts[q], cuts[q + 1] - cuts[q]) for q in range(len(cuts) - 1)]

    def chain(kind, LST, terms, j, n_name, tp_name, tbl_name, tblok_name, n_, tbl_, msz, tg_, ck_, en_):
        """leaves over the literal list LST (= terms) and their step chain; returns (lines, leaves, TM sum, sum expr, proof expr)"""
        fn = 'kev 256 (xpt s)' if kind == 'V' else 'kevD 256 (xpt s)'
        tail = '' if kind == 'V' else f' {j}'
        step = 'tm_step_val' if kind == 'V' else f'tm_step_der {j}'
        nil = 'tm_nil_val' if kind == 'V' else f'tm_nil_der {j}'
        out = []; lits = []
        sl = slices_list(terms, None if kind == 'V' else j, msz)
        for q, (a, m) in enumerate(sl):
            ch = terms[a:a + m]; assert W.digOK(D, ch)
            T = W.chunkTM(n_, tp, tbl_, ch) if kind == 'V' else W.chunkTMD(n_, tp, tbl_, j, ch)
            lits.append(T)
            chx = f'(({LST}.drop {a}).take {m})'
            out.append(f'def {tg_}{q} : TM := {W.lit_tm(T)}')
            if kind == 'V':
                out.append(f'theorem {ck_}{q} : (tmsub (chunkTM {n_name} tp {tbl_name} {chx}) {tg_}{q} && digOK 256 {D} {chx}) = true := by decide +kernel')
            else:
                out.append(f'theorem {ck_}{q} : (tmsub (chunkTMD {n_name} tp {tbl_name} {j} {chx}) {tg_}{q} && digOK 256 {D} {chx}) = true := by decide +kernel')
        acc = W.ZERO_TM
        for q in reversed(range(len(sl))):
            acc = W.tm_add(lits[q], acc)
        Lg = len(terms)
        out.append(f'theorem {en_} : TMEncl TM.zero tau (fun s => {fn} ({LST}.drop {Lg}){tail}) := {nil} {LST} {Lg} rfl')
        sumx = 'TM.zero'; prf = en_
        for q in reversed(range(len(sl))):
            a, m = sl[q]
            sumx = f'(TM.add {tg_}{q} {sumx})'
            lf = (f'({st["leaf"][0]} tauOK {tp_name} {tblok_name} _ {tg_}{q} {ck_}{q})' if kind == 'V'
                  else f'({st["leaf"][1]} tauOK {tp_name} {tblok_name} {j} _ {tg_}{q} {ck_}{q})')
            prf = f'({step} {LST} {a} {m} {lf} {prf})'
        return out, len(sl), acc, sumx, prf

    def seg_chain(kind, k, j):
        """V / D chain of row k (column j) over its segments"""
        row = rows[k]; segs = SEGS[k]
        fn = 'kev 256 (xpt s)' if kind == 'V' else 'kevD 256 (xpt s)'
        tail = '' if kind == 'V' else f' {j}'
        app = 'tm_app_val' if kind == 'V' else f'tm_app_der {j}'
        rowl = 'tm_row_val' if kind == 'V' else f'tm_row_der {j}'
        n_, tbl_ = (nV, tblV) if kind == 'V' else (nJ, tblJ)
        nm_, tpn_, tbln_, tbok_ = ('nV', 'tpOKV', 'tblV', 'tblOKV') if kind == 'V' else ('nJ', 'tpOKJ', 'tblJ', 'tblOKJ')
        out = []; nleaf = 0; sums = []
        for g, (a0, a1) in enumerate(segs):
            SG = f'{RS}.sg{k}_{g}'
            seg = row[a0:a1]
            o1, n1, acc, sm, pm = chain(kind, SG, seg, j, nm_, tpn_, tbln_, tbok_, n_, tbl_, MV if kind == 'V' else MD, f'l{g}_', st['check'] % g, st['end'] % g)
            out += o1; nleaf += n1
            out.append(f'def S{g} : TM := {W.lit_tm(acc)}')
            out.append(f'theorem f{g} : TMEncl S{g} tau (fun s => {fn} {SG}{tail}) :=')
            out.append(f'  encl_of_tmsub (by decide +kernel : tmsub {sm} S{g} = true) {pm}')
            sums.append(acc)
        G = len(segs)
        tot = sums[G - 1]
        for g in reversed(range(G - 1)):
            tot = W.tm_add(sums[g], tot)
        sumexpr = f'S{G - 1}'; prf = f'f{G - 1}'
        for g in reversed(range(G - 1)):
            rest = f'{RS}.sg{k}_{G - 1}'
            for h in reversed(range(g + 1, G - 1)):
                rest = f'{RS}.sg{k}_{h} ++ ({rest})'
            sumexpr = f'(TM.add S{g} {sumexpr})'
            prf = f'({app} {RS}.sg{k}_{g} ({rest}) f{g} {prf})'
        out.append(f'theorem rowe : TMEncl {sumexpr} tau (fun s => {fn} ({concat_expr(k)}){tail}) := {prf}')
        out.append(f'def cp0 : TM := {W.lit_tm(tot)}')
        out.append(f'theorem fin : TMEncl cp0 tau (fun s => {fn} ({ROW}{k}.drop 0){tail}) :=')
        out.append(f'  {rowl} {RS}.hrow{k} (encl_of_tmsub (by decide +kernel : tmsub {sumexpr} cp0 = true) rowe)')
        Kt = nVt if kind == 'V' else nJt
        Tt = (tot[0][:Kt], tot[1] + W.cdiv(W.tailN(tp, Kt, W.mags(tot[0]), 0), W.ONEN))
        out.append(f'def cpt : TM := {W.lit_tm(Tt)}')
        out.append(f'theorem fint : TMEncl cpt tau (fun s => {fn} ({ROW}{k}.drop 0){tail}) :=')
        out.append(f'  encl_of_tmsub (by decide +kernel : tmsub (tmtrunc {Kt} tp cp0) cpt = true) (encl_tmtrunc tauOK (tpOK_le tpOK (by decide +kernel)) fin)')
        return out, nleaf, Tt

    mods_V = []; mods_D = []; mods_B = []
    for k in range(11):
        tag = f'V{k:02d}'; mod = f'{pre}{tag}{SUF}'; mods_V.append((mod, 0))
        if mod != want:
            continue
        body, nl, Tt = seg_chain('V', k, None)
        Lm = header([f'{pre}TblChk{SUF}', *(m % k if '%' in m else m for m in RSM)], f'{mod} ({MK}): line {TAG}, values of row {k}: {nl} leaves in {len(SEGS[k])} row segments, truncated model cpt')
        Lm[Lm.index(f'namespace {NS}')] = f'namespace {NS}.{tag}'
        Lm += body + ['', f'end {NS}.{tag}', '', f'#print axioms {NS}.{tag}.fint', '']
        write_mod(mod, Lm)
    for k in range(11):
        groups = []; cur = []; curn = 0
        for j in range(11):
            nl = sum(len(seg_slices(rows[k], a0, a1, j, MD)) for a0, a1 in SEGS[k])
            if cur and curn + nl > DBUD:
                groups.append(cur); cur = []; curn = 0
            cur.append(j); curn += nl
        if cur:
            groups.append(cur)
        for p, grp in enumerate(groups):
            mod = f'{pre}D{k:02d}g{p}{SUF}'; mods_D.append((mod, 0))
            if mod != want:
                continue
            parts = []; ntot = 0
            for j in grp:
                body, nl, Tt = seg_chain('D', k, j)
                tag = f'D{k:02d}_{j:02d}'
                parts += [f'namespace {NS}.{tag}', ''] + body + ['', f'end {NS}.{tag}', '']
                ntot += nl
            Lm = header([f'{pre}TblChk{SUF}', *(m % k if '%' in m else m for m in RSM)], f'{mod} ({MK}): line {TAG}, partials {grp} of row {k}: {ntot} leaves in row segments', ns=False)
            Lm += parts + [f'#print axioms {NS}.D{k:02d}_{j:02d}.fint' for j in grp] + ['']
            write_mod(mod, Lm)
    # --- box constants ---
    EB = max(0, -min(sE))
    UN = []
    UX, UV, UW = [], [], []

    def iup(n_):
        r_ = math.isqrt(n_)
        return r_ if r_ * r_ == n_ else r_ + 1
    for i in range(11):
        A, B, C = (iup(z[i][0] ** 2 + z[i][1] ** 2) if st['modulus'] else abs(z[i][0]) + abs(z[i][1]) for z in (X, V, Wq))
        UX.append(A); UV.append(B); UW.append(C)
        n = 324 + sE[i] + rE; assert n >= 0
        UN.append(-((-(A * 2 ** 68 + tauN * 2 ** 34 * B + tauN ** 2 * C + rM * 2 ** n)) // 2 ** 68))
    UN.append((abs(emN) + tauN) * 2 ** 222)
    RN = [2 ** (sE[i] + EB) for i in range(11)] + [0]
    modK = f'{pre}BoxK{SUF}'
    LK = header(['HUTMSeg_race147i_v1'], f'{modK} ({MK}): box constants of line {TAG}: slot bounds UN (S-scaled), radii RN = 2^(sE + EB), EB = {EB}')
    LK += [f'def EB : Nat := {EB}', 'def UNl : List Nat := [' + ', '.join(map(str, UN)) + ']',
           'def RNl : List Nat := [' + ', '.join(map(str, RN)) + ']',
           'def UNf (i : Fin 12) : Nat := UNl.getD i 0', 'def RNf (i : Fin 12) : Nat := RNl.getD i 0']
    if st['modulus']:
        LK += ['def uxl : List Nat := [' + ', '.join(map(str, UX)) + ']', 'def uvl : List Nat := [' + ', '.join(map(str, UV)) + ']',
               'def uwl : List Nat := [' + ', '.join(map(str, UW)) + ']',
               'def uxf (i : Fin 11) : Nat := uxl.getD i 0', 'def uvf (i : Fin 11) : Nat := uvl.getD i 0', 'def uwf (i : Fin 11) : Nat := uwl.getD i 0']
    LK += ['', f'end {NS}', '']
    write_mod(modK, LK)

    def box_chain(k, j):
        row = rows[k]; segs = SEGS[k]
        out = []; nch = 0; vs = []
        for g, (a0, a1) in enumerate(segs):
            SG = f'{RS}.sg{k}_{g}'
            sl = seg_slices(row, a0, a1, j, MB)
            vals = [W.boxN(UN, RN, j, row[a0 + a:a0 + a + m]) for (a, m) in sl]
            for q, (a, m) in enumerate(sl):
                out.append(f'theorem b{g}_{q} : boxN2 UNf RNf {j} (({SG}.drop {a}).take {m}) ≤ {vals[q]} := by decide +kernel')
            Lg = a1 - a0
            out.append(f'theorem bsend{g} : boxN2 UNf RNf {j} ({SG}.drop {Lg}) ≤ 0 := boxN2_nil UNf RNf {j} {SG} {Lg} rfl')
            vg = sum(vals); vs.append(vg)
            sumx = '0'; prf = f'bsend{g}'
            for q in reversed(range(len(sl))):
                a, m = sl[q]
                sumx = f'({vals[q]} + {sumx})'
                prf = f'(boxN2_step UNf RNf {j} {SG} {a} {m} b{g}_{q} {prf})'
            out.append(f'theorem bseg{g} : boxN2 UNf RNf {j} {SG} ≤ {vg} :=')
            out.append(f'  le_trans {prf} (by decide +kernel : {sumx} ≤ {vg})')
            nch += len(sl)
        G = len(segs)
        sumexpr = f'{vs[G - 1]}'; prf = f'bseg{G - 1}'
        for g in reversed(range(G - 1)):
            rest = f'{RS}.sg{k}_{G - 1}'
            for h in reversed(range(g + 1, G - 1)):
                rest = f'{RS}.sg{k}_{h} ++ ({rest})'
            sumexpr = f'({vs[g]} + {sumexpr})'
            prf = f'(box_app {RS}.sg{k}_{g} ({rest}) bseg{g} {prf})'
        V_ = sum(vs)
        assert V_ == W.boxN(UN, RN, j, row)
        out.append(f'theorem browe : boxN2 UNf RNf {j} ({concat_expr(k)}) ≤ {sumexpr} := {prf}')
        out.append(f'theorem bfin : boxN2 UNf RNf {j} ({ROW}{k}.drop 0) ≤ {V_} :=')
        out.append(f'  box_row {RS}.hrow{k} (le_trans browe (by decide +kernel : {sumexpr} ≤ {V_}))')
        return out, nch, V_

    cBv = {}
    for k in range(11):
        groups = []; cur = []; curn = 0
        for j in range(11):
            nc = sum(len(seg_slices(rows[k], a0, a1, j, MB)) for a0, a1 in SEGS[k])
            if cur and curn + nc > BBUD:
                groups.append(cur); cur = []; curn = 0
            cur.append(j); curn += nc
        if cur:
            groups.append(cur)
        for p, grp in enumerate(groups):
            mod = f'{pre}B{k:02d}g{p}{SUF}'; mods_B.append((mod, 0))
            if mod != want:
                continue
            parts = []; ntot = 0
            for j in grp:
                body, nc, V_ = box_chain(k, j)
                tag = f'B{k:02d}_{j:02d}'
                parts += [f'namespace {NS}.{tag}', ''] + body + ['', f'end {NS}.{tag}', '']
                ntot += nc
            Lm = header([modK, *(m % k if '%' in m else m for m in RSM)], f'{mod} ({MK}): line {TAG}, box sums of row {k}, columns {grp}: {ntot} chunks of <= {MB} nonzero terms in row segments', ns=False)
            Lm += parts + [f'#print axioms {NS}.B{k:02d}_{j:02d}.bfin' for j in grp] + ['']
            write_mod(mod, Lm)
    # --- bridge (as v3) ---
    LD = st['data'] % NAME
    modF = f'{pre}{SUF}'
    if modF != want:
        return
    for k in range(11):
        for j in range(11):
            V_ = W.boxN(UN, RN, j, rows[k]); cBv[(k, j)] = (V_, -((-V_) // 2 ** EB))
    imps = [m for m, _ in mods_V] + [m for m, _ in mods_D] + [m for m, _ in mods_B] + [modK] + [m % NAME if '%' in m else m for m in st['last_imports']]
    LF = header(imps, f'{modF} ({MK}): line {TAG} in cdeg\'s TubeIface2 form over {LD} (tmv, tmj, boxl)')
    LF[LF.index(OPENS)] = OPENS + ' ' + st['open']
    for i in range(11):
        LF += [f'theorem xs{i} (s : ℝ) : xpt s ⟨{i}, by decide⟩ = ptE (({LD}.L.em + s : ℝ) : ℂ) ({LD}.L.cen s) ⟨{i}, by decide⟩ := by',
               f'  have hx : {LD}.L.xre ⟨{i}, by decide⟩ = {X[i][0]} := rfl',
               f'  have hy : {LD}.L.xim ⟨{i}, by decide⟩ = {X[i][1]} := rfl',
               f'  have hv : {LD}.L.vre ⟨{i}, by decide⟩ = {V[i][0]} := rfl',
               f'  have hw : {LD}.L.vim ⟨{i}, by decide⟩ = {V[i][1]} := rfl',
               f'  have ha : {LD}.L.wre ⟨{i}, by decide⟩ = {Wq[i][0]} := rfl',
               f'  have hb : {LD}.L.wim ⟨{i}, by decide⟩ = {Wq[i][1]} := rfl',
               f'  show pev [CB.cen ⟨{X[i][0]}, {X[i][1]}, 0⟩, CB.cen ⟨{V[i][0]}, {V[i][1]}, 0⟩, CB.cen ⟨{Wq[i][0]}, {Wq[i][1]}, 0⟩] s = _',
               '  simp only [ptE, TLine.cen, curveX, TLine.Xm, TLine.Vm, TLine.Wm, CdegC42iii.cg, hx, hy, hv, hw, ha, hb, pev, CB.cen]',
               '  simp',
               '  ring', '']
    E2 = emN * 2 ** 222
    LF += [f'theorem xs11 (s : ℝ) : xpt s ⟨11, by decide⟩ = ptE (({LD}.L.em + s : ℝ) : ℂ) ({LD}.L.cen s) ⟨11, by decide⟩ := by',
           f'  have he : {LD}.L.emN = {emN} := rfl']
    if st.get('short_last'):                   # em = 0 in the first edition: a shorter proof
        LF += [f'  show pev [CB.cen ⟨{E2}, 0, 0⟩, CB.cen ⟨{W.ONEN}, 0, 0⟩] s = _',
               '  simp only [ptE, TLine.em, he, pev, CB.cen]',
               '  apply Complex.ext <;> simp <;> ring', '']
    else:
        LF += ['  have hS : (S : ℝ) = 2 ^ 256 := rfl',
               f'  have e0 : CB.cen ⟨{E2}, 0, 0⟩ = (({LD}.L.em : ℝ) : ℂ) := by',
               '    apply Complex.ext',
               f'    · show (({E2} : ℤ) : ℝ) / S = {LD}.L.em',
               '      unfold TLine.em; rw [he, hS]; norm_num',
               '    · show ((0 : ℤ) : ℝ) / S = 0',
               '      simp',
               f'  have e1 : CB.cen ⟨{W.ONEN}, 0, 0⟩ = 1 := by',
               '    apply Complex.ext',
               f'    · show (({W.ONEN} : ℤ) : ℝ) / S = 1',
               '      rw [hS]; norm_num',
               '    · show ((0 : ℤ) : ℝ) / S = 0',
               '      simp',
               f'  show pev [CB.cen ⟨{E2}, 0, 0⟩, CB.cen ⟨{W.ONEN}, 0, 0⟩] s = (({LD}.L.em + s : ℝ) : ℂ)',
               '  rw [e0, e1]',
               '  simp only [pev]',
               '  push_cast',
               '  ring', '']
    LF += [f'theorem xpt_eq (s : ℝ) : xpt s = ptE (({LD}.L.em + s : ℝ) : ℂ) ({LD}.L.cen s) := by',
           '  funext i', '  fin_cases i'] + [f'  · exact xs{i} s' for i in range(12)] + ['',
           f'theorem tau_eq : tau = {LD}.L.h := by unfold tau TLine.h; rfl', '']
    LF.append('def cV : Fin 11 → TM := ![' + ', '.join(f'V{k:02d}.cpt' for k in range(11)) + ']')
    LF.append('def cJ : Fin 11 → Fin 11 → TM := ![' + ', '.join('![' + ', '.join(f'D{k:02d}_{j:02d}.cpt' for j in range(11)) + ']' for k in range(11)) + ']')
    LF += ['def RV (k : Fin 11) (m : ℕ) : Rect := Rof (cV k) m', 'def bV (k : Fin 11) : ℕ := (cV k).r',
           'def RJ (k j : Fin 11) (m : ℕ) : Rect := Rof (cJ k j) m', 'def bJ (k j : Fin 11) : ℕ := (cJ k j).r']
    LF.append('def cB : Fin 11 → Fin 11 → ℕ := ![' + ', '.join('![' + ', '.join(str(cBv[(k, j)][1]) for j in range(11)) + ']' for k in range(11)) + ']')
    LF += ['', f'theorem heV : ∀ k : Fin 11, TMEncl (cV k) tau (fun s => kev 256 (xpt s) ({ROWS} k)) := by', '  intro k', '  fin_cases k']
    LF += [f'  · exact V{k:02d}.fint' for k in range(11)]
    LF += ['', f'theorem heJ : ∀ k j : Fin 11, TMEncl (cJ k j) tau (fun s => kevD 256 (xpt s) ({ROWS} k) j) := by', '  intro k j',
           '  fin_cases k <;> fin_cases j']
    LF += [f'  · exact D{k:02d}_{j:02d}.fint' for k in range(11) for j in range(11)]
    LF += ['', 'theorem hbox_of (UN RN : Fin 12 → Nat) (j : Nat) (f : List (ℕ × ℤ)) (v E c : Nat) (h : boxN2 UN RN j (f.drop 0) ≤ v)',
           '    (hc : v ≤ 2 ^ E * c) : boxN UN RN j f ≤ 2 ^ E * c := by',
           '  rw [← boxN2_eq]; exact le_trans h hc', '',
           f'theorem hB : ∀ k j : Fin 11, boxN UNf RNf j ({ROWS} k) ≤ 2 ^ EB * cB k j := by', '  intro k j', '  fin_cases k <;> fin_cases j']
    LF += [f'  · exact hbox_of UNf RNf _ _ _ _ _ B{k:02d}_{j:02d}.bfin (by decide +kernel)' for k in range(11) for j in range(11)]
    T_, F_, R_, B_ = st['forms']
    LF += ['', f'open {LD} in', f'theorem tmv : {T_}TMVc {R_}L.em L.h L.cen KV RV (fun k => (bV k : ℝ) / S) :=',
           f'  tmvc_of{F_} {R_}L KV cV xpt tau xpt_eq tau_eq (by decide +kernel) heV', '',
           f'open {LD} in', f'theorem tmj : {T_}TMJc {R_}L.em L.h L.cen KJ RJ (fun k j => (bJ k j : ℝ) / S) :=',
           f'  tmjc_of{F_} {R_}L KJ cJ xpt tau xpt_eq tau_eq (by decide +kernel) heJ', '',
           f'open {LD} in', f'theorem boxl : {T_}BoxLc {R_}L.em L.h L.cen L.r (fun k j => (cB k j : ℝ) / S * L.rt) :=',
           f'  boxl_of{F_} {R_}L UNf RNf EB cB ({B_}' + ' (by decide +kernel)' * (6 if st['modulus'] else 3) + ')',
           '    (by decide +kernel) (by decide +kernel) hB', '', f'end {NS}', '',
           f'#print axioms {NS}.tmv', f'#print axioms {NS}.tmj', f'#print axioms {NS}.boxl', '']
    write_mod(modF, LF)
