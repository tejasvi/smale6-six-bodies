#!/usr/bin/env python3

import argparse
import hashlib
import json
import os
import sys
import time

import numpy as np

sys.set_int_max_str_digits(0)
S = 'BOXLIB'
for _p in (S + '/d3lean/ptm/kill', S + '/d3np_adisc'):
    if _p not in sys.path:
        sys.path.insert(0, _p)
import prodrec_verify_v1 as PV
import ptm_ref_v1 as R
import ptm_kill_v1 as KL
import ptm_emit_v1 as E
import ptm_pp_gen_v1 as PG
import ptm_pp_gen_v2 as G2
import ptm_killcx_v1 as KC

P = PV.P
ONE60 = 1 << 60
PL = '[PM1, PM2, PM3, PA, PB]'
SELF = hashlib.sha256(open(os.path.abspath(__file__), 'rb').read()).hexdigest()[:16]
LAYS = {6: dict(mod='PTMF3Leaf_Lay6_v1', lay='LAY6', decP='decP6', decCM='decCM6', pins_open='open PTMGb1 PTMF3Leaf'),
        8: dict(mod='PTMGb1Lay_v1', lay='LAYg', decP='decP', decCM='decCM', pins_open='open PTMGb1'),
        10: dict(mod='PTMF3Leaf_Lay10_v1', lay='LAY10', decP='decP10', decCM='decCM10', pins_open='open PTMGb1 PTMF3Leaf'),
        12: dict(mod='PTMF3Leaf_Lay12_v1', lay='(D3PTM.Esc.LAY12)', decP='decP12', decCM='decCM12',
                 pins_open='open PTMGb1 PTMF3Leaf')}
ESC12 = S + '/d3mult/esc/D3PTMEscLay12_v1.lean'
LAYF = ('n', 'd', 'SC', 's', 'NK', 'NKpos', 'NFpos', 'ONE', 'HALF', 'MS', 'TOPK', 'ONESF', 'BIASF', 'ONESK', 'BIASKF',
        'KEEPF', 'BIASK', 'KEEPALL', 'HIGH', 'BAD')

def coefs_k(ly, Pk):

    u = ly.unpack(Pk)
    cs = [u[a] for a in ly.K]
    assert ly.pack(dict(zip(ly.K, cs))) == Pk, 'component is not canonical'
    while cs and cs[-1] == 0:
        cs.pop()
    return cs

def pack_k(KB, cs):

    return sum(c << b for b, c in zip(KB, cs))

def same_lay_gb1(ly):

    lg = R.Lay(3, 8, 60, 184)
    return all(getattr(ly, f) == getattr(lg, f) for f in LAYF) and list(ly.K) == list(lg.K) and ly.D == lg.D

def walk_stats(prog, outs):

    w, nref = 0, 0
    for t in prog:
        if t[0] in ('add', 'sub', 'mul'):
            w += (t[1] - 1) + (t[2] - 1)
            nref += 2
        elif t[0] in ('neg', 'norm', 'rcp'):
            w += t[1] - 1
            nref += 1
        elif t[0] == 'smul':
            w += t[2] - 1
            nref += 1
    n = len(prog)
    reads = [k for row in outs for k in (row if isinstance(row, list) else [row])]
    return dict(nodes=n, mul=sum(1 for t in prog if t[0] == 'mul'), rcp=sum(1 for t in prog if t[0] == 'rcp'),
                refs=nref, walk_cells=w, mean_ref=round(w / max(1, nref) + 1, 1), reads=len(reads),
                read_cells=sum(n + (n - 1 - k) for k in reads))

def pick(rec, d):
    for want in (1, 4, 3):
        for x in rec['results']:
            if (x.get('ok') and x.get('d') == d and not x.get('chart')
                    and want in ((x.get('kill') or {}).get('passing') or [])):
                return x['cls']
    return None

def leaf_data(rec, ci):

    x = rec['results'][ci]
    d = int(x['d'])
    chart = tuple(x.get('chart') or ())
    t0 = time.time()
    pins, bok = PV.setup_deg(rec, d)
    G = P.G
    ly = G['ly']
    assert bok, 'b pin rcp guard'
    cenD = [(PV.dec_int(a), PV.dec_int(b)) for a, b in x['cenZ']]
    rad = [int(v) for v in x['rad']]
    assert all(R.cm_mk(ly, a, b)[1] for a, b in cenD) and min(rad) > 0
    ob = PV.D.outer_boxes({'cenD': cenD, 'rad': rad})
    sysm = P.system_for(chart)
    sys2 = G2.System(ly.ONE, 5, lambda Bd, p=chart: P.rows_a(Bd, p))
    assert sys2.Fprog == sysm.Fprog and sys2.Fo == sysm.Fo
    cos = PV.centre_coefs(ly, cenD, G['N'], d)
    Ym, cv, bv = PV.rebuild(ly, sysm, cos)
    t1 = time.time()
    kr_dsl = PV.krawczyk(ly, sysm, cenD, Ym, pins, rad)
    t2 = time.time()
    kr_v2 = PV.krawczyk(ly, sys2, cenD, Ym, pins, rad)
    t3 = time.time()

    Bk, kouts, sargs, kprog, KO, used = P.ksys_for(chart)
    T0, T1, T2 = G['T']
    svals = Bk.evaluate([sargs[P.SEEDS[i]] for i in used], cv, bv, [T0, T1, T2])
    seedD = [PG.to_model(ly, P.taylor3(1 / np.broadcast_to(np.asarray(v, dtype=complex), T0.shape), G['N'], d)[0])[1]
             for v in svals]
    kf = P.kill_for({'chart': chart}, (cos, cenD, cv, bv), rad, pins)
    cen = [R.cm_mk(ly, *p)[0] for p in cenD]
    seeds = [R.cm_mk(ly, *p)[0] for p in seedD]
    resk, okp = R.eval_prog(ly, kprog, [R.cm_adde(c, r) for c, r in zip(cen, rad)], pins, seeds)
    A1, M5, L0, Nm, Q = [R.node_at(resk, k) for k in KO]
    kt = P.kill_tests(ly, A1, M5, L0, Nm, Q)
    dU = -((-(1 << G['SC'])) // 1000)
    qs = used.index(P.SEEDS.index('L0'))
    test = next((t for t in (1, 4, 3) if t in kt['passing']), kt['kill'])
    kd = (test, KL.lo_best(ly, M5), KL.lo_best(ly, L0), KL.lo_best(ly, Nm))
    klean = KC.kill_check_c(ly, dU, kprog, KO[:4], cenD, rad, pins, seedD, qs, kd)
    t4 = time.time()
    return dict(cls=ci, label=x.get('label'), d=d, chart=list(chart), r=rec['r'], ly=ly, pins=pins,
                cenD=cenD, rad=rad, Ym=Ym, seedD=seedD, sys2=sys2, kprog=kprog, KO=KO, qs=qs, dU=dU, kd=kd,
                ob_same=(ob == x.get('ob')), kr_dsl=kr_dsl, kr_v2=kr_v2, kill_rec=x.get('kill'), kill_for=kf, okp=okp,
                kill_tests=kt, kill_lean_mirror=bool(klean), N=G['N'], rec_B=x.get('maxBrow'),
                sec=dict(setup_Y=t1 - t0, tube_dsl=t2 - t1, tube_v2=t3 - t2, kill=t4 - t3))

def verdict_line(L):
    return ('class %d (label %s) d%d chart %s r %.6g: ob %s | tube DSL-J %s m %+.3e B %.4f (record B %.4f) | tube diffP-J '
            '%s m %+.3e B %.4f | kill passing record %s rerun %s, okp %s, Lean mirror killCheckC test %d: %s | sec %s' % (
                L['cls'], L['label'], L['d'], ''.join(L['chart']) or 'H', L['r'], 'same' if L['ob_same'] else 'DIFF',
                L['kr_dsl']['st'], L['kr_dsl']['margin'], L['kr_dsl']['maxBrow'], L['rec_B'] or float('nan'),
                L['kr_v2']['st'], L['kr_v2']['margin'], L['kr_v2']['maxBrow'],
                (L['kill_rec'] or {}).get('passing'), L['kill_for'].get('passing'), L['okp'], L['kd'][0],
                L['kill_lean_mirror'], {k: round(v, 1) for k, v in L['sec'].items()}))

def all_ok(L):
    claimed = set((L['kill_rec'] or {}).get('passing') or [])
    return (L['ob_same'] and L['kr_dsl']['st'] == 'PASS' and L['kr_v2']['st'] == 'PASS' and L['okp']
            and claimed <= set(L['kill_for'].get('passing') or []) and L['kd'][0] in (1, 3, 4) and L['kd'][0] in claimed
            and L['kill_lean_mirror'])

# ------------------------------------------------------------------ Lean text
def cl_fn(ly, KB):
    def cl(Pk):
        cs = coefs_k(ly, Pk)
        assert pack_k(KB, cs) == Pk
        return '[' + ', '.join(E.intl(c) for c in cs) + ']'
    return cl

def header(imports, doc, ns, opens):
    return ['\n'.join('import %s' % m for m in imports), '', 'set_option autoImplicit false',
            'set_option maxRecDepth 100000', '', '/-! %s -/' % doc, '', 'namespace %s' % ns, '',
            'open %s' % ' '.join(opens), '', 'noncomputable section', '']

def footer(ns):
    return ['end', '', 'end %s' % ns, '']

def write_new(path, lines):
    assert not os.path.exists(path), 'refusing to overwrite %s' % path
    txt = '\n'.join(lines)
    with open(path, 'w') as f:
        f.write(txt)
    return dict(path=path, bytes=len(txt.encode()), sha16=hashlib.sha256(txt.encode()).hexdigest()[:16])

def lay6_module(ly6, outdir):
    KB = [ly6.s * ly6.idx(a) for a in ly6.K]
    L = ['import PTMGb1Lay_v1', '', 'set_option autoImplicit false', '',
         '/-! Layout and data decoder of the F3 a-plane leaves at degree 6 (`PTMF3Leaf_Lay6_v1.lean`, generated by',
         'gen_f3_leaf_v1.py). `LAY6`: the packed layout (n 3, d 6, SC 60, s 184). `KB6`: the bit position `s idx a` of each',
         'kept monomial `a`, in the order of `ptm_ref_v1.monos`. Degree-8 leaves use `PTMGb1.LAYg` and `PTMGb1.KBg`. -/', '',
         'namespace PTMF3Leaf', '', E.lay_def(ly6, 'LAY6'),
         'theorem LAY6_ok : PTM.layOK LAY6 = true := by decide +kernel', '',
         'def KB6 : List Nat := [%s]' % ', '.join(str(b) for b in KB), '',
         '/-- a packed pair from two coefficient lists -/',
         'def decP6 (p : List Int × List Int) : Int × Int := (PTMGb1.packK KB6 p.1, PTMGb1.packK KB6 p.2)', '',
         '/-- a data model from two coefficient lists -/',
         'def decCM6 (re im : List Int) (L e : Nat) : PTM.CM := ⟨PTMGb1.packK KB6 re, PTMGb1.packK KB6 im, L, e⟩', '',
         'end PTMF3Leaf', '', '#print axioms PTMF3Leaf.LAY6_ok', '']
    return write_new(os.path.join(outdir, 'PTMF3Leaf_Lay6_v1.lean'), L)

def lay_module_d(d, ly, outdir):

    KB = [ly.s * ly.idx(a) for a in ly.K]
    nm = 'PTMF3Leaf_Lay%d_v1' % d
    L = ['import PTMGb1Lay_v1', '', 'set_option autoImplicit false', '',
         '/-! Layout and data decoder of the F3 a-plane leaves at degree %d (`%s.lean`, generated by' % (d, nm),
         'gen_f3_leaf_v1.py). `LAY%d`: the packed layout (n 3, d %d, SC 60, s 184). `KB%d`: the bit position `s idx a` of' % (d, d, d),
         'each kept monomial `a`, in the order of `ptm_ref_v1.monos`. -/', '',
         'namespace PTMF3Leaf', '', E.lay_def(ly, 'LAY%d' % d),
         'def KB%d : List Nat := [%s]' % (d, ', '.join(str(b) for b in KB)), '',
         '/-- a packed pair from two coefficient lists -/',
         'def decP%d (p : List Int × List Int) : Int × Int := (PTMGb1.packK KB%d p.1, PTMGb1.packK KB%d p.2)' % (d, d, d), '',
         '/-- a data model from two coefficient lists -/',
         'def decCM%d (re im : List Int) (L e : Nat) : PTM.CM := ⟨PTMGb1.packK KB%d re, PTMGb1.packK KB%d im, L, e⟩' % (d, d, d), '',
         'end PTMF3Leaf', '']
    return write_new(os.path.join(outdir, nm + '.lean'), L)

def lay12_module(ly, outdir):

    assert E.lay_def(ly, 'LAY12') in open(ESC12).read(), 'D3PTMEscLay12_v1 differs from the mirror layout'
    KB = [ly.s * ly.idx(a) for a in ly.K]
    nm = 'PTMF3Leaf_Lay12_v1'
    L = ['import D3PTMEscLay12_v1', 'import PTMGb1Lay_v1', '', 'set_option autoImplicit false', '',
         '/-! Data decoder of the F3 a-plane leaves at degree 12 (`%s.lean`, generated by gen_f3_leaf_v1.py). The' % nm,
         'layout is `D3PTM.Esc.LAY12` of D3PTMEscLay12_v1 (n 3, d 12, SC 60, s 184), whose literal the generator checks',
         'against the mirror layout. `KB12`: the bit position `s idx a` of each kept monomial `a`, in the order of',
         '`ptm_ref_v1.monos`. -/', '',
         'namespace PTMF3Leaf', '',
         'def KB12 : List Nat := [%s]' % ', '.join(str(b) for b in KB), '',
         '/-- a packed pair from two coefficient lists -/',
         'def decP12 (p : List Int × List Int) : Int × Int := (PTMGb1.packK KB12 p.1, PTMGb1.packK KB12 p.2)', '',
         '/-- a data model from two coefficient lists -/',
         'def decCM12 (re im : List Int) (L e : Nat) : PTM.CM := ⟨PTMGb1.packK KB12 re, PTMGb1.packK KB12 im, L, e⟩', '',
         'end PTMF3Leaf', '']
    return write_new(os.path.join(outdir, nm + '.lean'), L)

def layok_module(d, outdir):

    lay, imp = (('LAY10', 'PTMF3Leaf_Lay10_v1') if d == 10 else ('D3PTM.Esc.LAY12', 'D3PTMEscLay12_v1'))
    nm = 'PTMF3Leaf_Lay%dok_v1' % d
    L = ['import %s' % imp, '', 'set_option autoImplicit false', '',
         '/-! `layOK` of the degree-%d layout of the F3 leaves (`%s.lean`, generated by gen_f3_leaf_v1.py). -/' % (d, nm), '',
         'namespace PTMF3Leaf', '', 'theorem LAY%d_ok : PTM.layOK %s = true := by decide +kernel' % (d, lay), '',
         'end PTMF3Leaf', '', '#print axioms PTMF3Leaf.LAY%d_ok' % d, '']
    return write_new(os.path.join(outdir, nm + '.lean'), L)

def chart_module(key, sys2, kprog, KO, qs, dU, outdir):
    one = 'Int.ofNat (nat_lit %d)' % ONE60
    nm = 'PTMF3Leaf_Chart%s_v1' % key
    L = ['import PTMLeafDefs_v2', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '',
         '/-! F3 a-plane chart %s programs (`%s.lean`, generated by gen_f3_leaf_v1.py). `FP_%s`: the five rows of' % (key, nm, key),
         '`ptm_adisc_v1.rows_a` (unknowns x, y and the three h coordinates, pins m1, m2, m3, a, b). `JP_%s`, `JO_%s`: the' % (key, key),
         'Jacobian `diffP` of `FP_%s` at `ONE = 2^60`. `KP_%s`: `ptm_adisc_v1.kill_prog_a` with outputs `KO_%s = [A1, M5x,' % (key, key, key),
         'L0x, num]`; `KQS_%s` indexes the seed of `1 / L0x`. `DU`: the light bound `ceil(2^60 / 1000)`. -/' % key, '',
         'namespace PTMF3Leaf', '',
         'def FP_%s : List PTM.Node := %s' % (key, E.prog(sys2.Fprog)), '',
         'def FO_%s : List Nat := %s' % (key, sys2.Fo), '',
         'def JP_%s : List PTM.Node := %s' % (key, E.prog(sys2.Jprog)), '',
         'def JO_%s : List (List Nat) := %s' % (key, sys2.Jo), '',
         'theorem JP_%s_eq : (PTM.diffP (%s) 5 FP_%s).1 = JP_%s := by decide +kernel' % (key, one, key, key), '',
         'theorem JO_%s_eq : PTM.jacOut (PTM.diffP (%s) 5 FP_%s).2 FO_%s 5 = JO_%s := by decide +kernel' % (
             key, one, key, key, key), '',
         'theorem FP_%s_wf : PTM.progWFb 3 FP_%s = true := by decide +kernel' % (key, key), '',
         'theorem FO_%s_in : PTM.outsInb FO_%s FP_%s = true := by decide +kernel' % (key, key, key), '',
         'def KP_%s : List PTM.Node := %s' % (key, E.prog(kprog)), '',
         'def KO_%s : List Nat := %s' % (key, list(KO[:4])), '',
         'def KQS_%s : Nat := %d' % (key, qs), '',
         'def DU : Nat := %s' % E.nat(dU), '',
         'theorem KP_%s_wf : PTM.progWFb 3 KP_%s = true := by decide +kernel' % (key, key), '',
         'theorem KO_%s_in : PTM.outsInb KO_%s KP_%s = true := by decide +kernel' % (key, key, key), '',
         'end PTMF3Leaf', '']
    path = os.path.join(outdir, nm + '.lean')
    if os.path.exists(path):
        assert open(path).read() == '\n'.join(L), 'existing %s differs from the regenerated text' % path
        return None
    return write_new(path, L)

def pins_module(tag, d, ly, pins, rec, src, outdir):
    lay_imp = LAYS[d]['mod']
    KB = [ly.s * ly.idx(a) for a in ly.K]
    cl = cl_fn(ly, KB)
    dec = LAYS[d]['decCM']
    ns = 'PTMF3Leaf.%s_d%d' % (tag, d)
    nm = 'PTMF3Leaf_%s_pins%d_v1' % (tag, d)
    b = rec['box']
    doc = ('Pins of F3 disc `%s` at degree %d (`%s.lean`, generated by gen_f3_leaf_v1.py from %s): `[m1, m2, m3, a, b]`\n'
           'of `ptm_adisc_v1.setup` (box %s, m1q %d, m2q %d, hq %d, acq %s, r %r over 2^30; b by the rcp pin program). -/' % (
               tag, d, nm, src, b['id'], b['m1q'], b['m2q'], b['hq'], rec['acq'], rec['r']))
    L = ['import %s' % lay_imp, '', 'set_option autoImplicit false', '', '/-! ' + doc, '', 'namespace %s' % ns, '',
         LAYS[d]['pins_open'], '', 'noncomputable section', '']
    for nmp, m in zip(('PM1', 'PM2', 'PM3', 'PA', 'PB'), pins):
        L.append('def %s : PTM.CM := %s %s %s %s %s' % (nmp, dec, cl(m[0]), cl(m[1]), E.nat(m[2]), E.nat(m[3])))
    L += [''] + footer(ns)
    return write_new(os.path.join(outdir, nm + '.lean'), L)

def tube_module(tag, Ld, key, src, outdir, fast=False):
    d, ci, ly = Ld['d'], Ld['cls'], Ld['ly']
    KB = [ly.s * ly.idx(a) for a in ly.K]
    cl = cl_fn(ly, KB)
    lay = LAYS[d]['lay']
    dp = LAYS[d]['decP']
    ns = 'PTMF3Leaf.%s_d%d%s' % (tag, d, '_fast' if fast else '')
    nm = 'PTMF3Leaf_%s_c%03d_d%d_v1%s' % (tag, ci, d, '_fast' if fast else '')
    c = 'C%d' % ci
    doc = ('F3 a-plane class tube of class %d (label %s) of disc `%s` at degree %d (`%s.lean`, generated by\n'
           'gen_f3_leaf_v1.py from %s). Leaf format v2: `%s_ok` names the literal `diffP` Jacobian of chart %s%s.\n'
           'Centre and radii from the record; preconditioner of degree %d rebuilt from the centre (prodrec_verify_v1.rebuild).%s' % (
               ci, Ld['label'], tag, d, nm, src, c, key,
               '' if fast else (', `%s_tubeT` the form of `PTM.tube_of_leaf`' % c), d,
               ('\nSame statement and data as the plain leaf; proof by the fast evaluator of PTMFastEq_v1.' if fast else '')))
    imps = ['PTMF3Leaf_%s_pins%d_v1' % (tag, d), 'PTMF3Leaf_Chart%s_v1' % key] + (['PTMFastEq_v1'] if fast else [])
    L = header(imps, doc, ns, ['PTMGb1', 'PTMF3Leaf', 'PTMF3Leaf.%s_d%d' % (tag, d)] if fast else
               ['PTMGb1', 'PTMF3Leaf'])
    proof = 'by rw [← PTMF.tubeCheckF_eq]; decide +kernel' if fast else 'by decide +kernel'
    L += ['def %s_cenK : List (List Int × List Int) := [%s]' % (c, ', '.join('(%s, %s)' % (cl(a), cl(b)) for a, b in Ld['cenD'])),
          'def %s_cen : List (Int × Int) := %s_cenK.map %s' % (c, c, dp),
          'def %s_rad : List Nat := [%s]' % (c, ', '.join(E.nat(r) for r in Ld['rad'])),
          'def %s_YK : List (List (List Int × List Int)) := [%s]' % (c, ', '.join(
              '[' + ', '.join('(%s, %s)' % (cl(m[0]), cl(m[1])) for m in row) + ']' for row in Ld['Ym'])),
          'def %s_Y : List (List (Int × Int)) := %s_YK.map (List.map %s)' % (c, c, dp), '',
          '#print "MARK %s_ok"' % c,
          'theorem %s_ok : PTM.tubeCheck %s FP_%s FO_%s JP_%s JO_%s %s_cen %s_rad %s_Y %s [] = true :=' % (
              c, lay, key, key, key, key, c, c, c, PL),
          '  ' + proof, '']
    if not fast:
        L += ['theorem %s_tubeT : PTM.tubeCheck %s FP_%s FO_%s (PTM.diffP (Int.ofNat %s.ONE) %s_cen.length FP_%s).1' % (
                  c, lay, key, key, lay, c, key),
              '    (PTM.jacOut (PTM.diffP (Int.ofNat %s.ONE) %s_cen.length FP_%s).2 FO_%s %s_cen.length) %s_cen %s_rad %s_Y' % (
                  lay, c, key, key, c, c, c, c),
              '    %s [] = true := by' % PL,
              '  have e1 : %s_cen.length = 5 := by decide +kernel' % c,
              '  have e2 : Int.ofNat %s.ONE = Int.ofNat (nat_lit %d) := rfl' % (lay, ONE60),
              '  rw [e1, e2, JP_%s_eq, JO_%s_eq]' % (key, key),
              '  exact %s_ok' % c, '']
    L += footer(ns) + ['#print axioms %s.%s_ok' % (ns, c)] + ([] if fast else ['#print axioms %s.%s_tubeT' % (ns, c)]) + ['']
    return write_new(os.path.join(outdir, nm + '.lean'), L)

def kill_module(tag, Ld, key, src, outdir):
    d, ci, ly = Ld['d'], Ld['cls'], Ld['ly']
    KB = [ly.s * ly.idx(a) for a in ly.K]
    cl = cl_fn(ly, KB)
    lay = LAYS[d]['lay']
    dp = LAYS[d]['decP']
    ns = 'PTMF3Leaf.%s_d%d' % (tag, d)
    tube = 'PTMF3Leaf_%s_c%03d_d%d_v1' % (tag, ci, d)
    nm = 'PTMF3Leaf_%s_c%03d_d%d_kill_v1' % (tag, ci, d)
    c = 'C%d' % ci
    t, lM5, lL0, lNum = Ld['kd']
    doc = ('Kill of class %d of disc `%s` at degree %d (`%s.lean`, generated by gen_f3_leaf_v1.py from %s):\n'
           '`PTM.killCheckC` (complex-safe tests, PTMKillCx_v1) test %d on the tube of `%s`, program `KP_%s`. Seeds rebuilt\n'
           'from the centre by the seed lines of `ptm_adisc_v1.kill_for`.' % (ci, tag, d, nm, src, t, tube, key))
    L = header([tube, 'PTMKillCx_v1'], doc, ns, ['PTMGb1', 'PTMF3Leaf'])
    L += ['def %s_seedK : List (List Int × List Int) := [%s]' % (c, ', '.join('(%s, %s)' % (cl(a), cl(b)) for a, b in Ld['seedD'])),
          'def %s_seed : List (Int × Int) := %s_seedK.map %s' % (c, c, dp), '',
          '#print "MARK %s_kill"' % c,
          'theorem %s_kill : PTM.killCheckC %s DU KP_%s KO_%s %s_cen %s_rad %s %s_seed KQS_%s ⟨%d, %s, %s, %s⟩ = true := by'
          % (c, lay, key, key, c, c, PL, c, key, t, E.nat(lM5), E.nat(lL0), E.nat(lNum)),
          '  decide +kernel', '']
    L += footer(ns) + ['#print axioms %s.%s_kill' % (ns, c), '']
    return write_new(os.path.join(outdir, nm + '.lean'), L)

def lay_cmd(argv):

    outdir, degs = argv[0], [int(v) for v in argv[1:] if v != '--layok']
    for d in degs:
        ly = R.Lay(3, d, 60, 184)
        p = os.path.join(outdir, LAYS[d]['mod'] + '.lean')
        if d == 8 or os.path.exists(p):
            print('EXISTS %s' % LAYS[d]['mod'], flush=True)
        else:
            f = lay6_module(ly, outdir) if d == 6 else (lay_module_d(d, ly, outdir) if d == 10 else lay12_module(ly, outdir))
            print('WROTE %s %d bytes sha16 %s' % (f['path'], f['bytes'], f['sha16']), flush=True)
        if '--layok' in argv and d in (10, 12) and not os.path.exists(os.path.join(outdir, 'PTMF3Leaf_Lay%dok_v1.lean' % d)):
            f = layok_module(d, outdir)
            print('WROTE %s %d bytes sha16 %s' % (f['path'], f['bytes'], f['sha16']), flush=True)
    return 0

def main():
    if sys.argv[1:2] == ['lay']:
        return lay_cmd(sys.argv[2:])
    ap = argparse.ArgumentParser()
    ap.add_argument('cmd', choices=['check', 'emit'])
    ap.add_argument('rec')
    ap.add_argument('tag', nargs='?')
    ap.add_argument('outdir', nargs='?')
    ap.add_argument('--c6', type=int, default=None)
    ap.add_argument('--c8', type=int, default=None)
    ap.add_argument('--cls', action='append', default=[], help='D:I class I at degree D')
    ap.add_argument('--layok', action='store_true', help='also emit PTMF3Leaf_Lay<d>ok_v1 for d10 / d12')
    ap.add_argument('--json', default='')
    a = ap.parse_args()
    eb = PV.engine_check()
    print('gen_f3_leaf_v1 sha16 %s | prodrec_verify_v1 sha16 %s engine pins %s | %s' % (
        SELF, PV.SELF, 'OK' if not eb else 'MISMATCH %s' % eb, PV.engine()), flush=True)
    rec = PV.load(a.rec)
    src = os.path.relpath(a.rec, S)
    lay = rec['layout']
    want = {6: a.c6, 8: a.c8}
    want.update({int(v.split(':')[0]): int(v.split(':')[1]) for v in a.cls})
    degs = [d for d in dict.fromkeys([int(lay['d1']), int(lay['d2'])]) if d in LAYS]
    assert degs and int(lay['SC']) == 60 and int(lay['s']) == 184, 'layout %s' % lay
    leaves = {}
    for d in degs:
        ci = want.get(d) if want.get(d) is not None else pick(rec, d)
        if ci is None:
            print('no degree-%d class picked' % d, flush=True)
            continue
        Ld = leaf_data(rec, ci)
        leaves[d] = Ld
        print('CHECK d%d %s' % (d, verdict_line(Ld)), flush=True)
        print('  kill_tests %s; KData %s; qs %d; seeds %d' % (Ld['kill_tests'], Ld['kd'], Ld['qs'], len(Ld['seedD'])),
              flush=True)
        st = dict(FP=walk_stats(Ld['sys2'].Fprog, Ld['sys2'].Fo), JP=walk_stats(Ld['sys2'].Jprog, Ld['sys2'].Jo),
                  KP=walk_stats(Ld['kprog'], list(Ld['KO'][:4])))
        Ld['stats'] = st
        print('  programs %s' % json.dumps(st), flush=True)
    ok = bool(leaves) and all(all_ok(Ld) for Ld in leaves.values()) and not eb
    print('ALL_OK %s' % ok, flush=True)
    summ = {d: dict(cls=L['cls'], label=L['label'], d=L['d'], chart=L['chart'], tube_dsl=L['kr_dsl'], tube_v2=L['kr_v2'],
                    kill_rec=L['kill_rec'], kill_rerun=L['kill_for'], kd=L['kd'], kill_lean_mirror=L['kill_lean_mirror'],
                    stats=L['stats'], sec=L['sec']) for d, L in leaves.items()}
    out = dict(gen=SELF, rec=a.rec, leaves=summ, all_ok=ok, files=[])
    if a.cmd == 'emit':
        assert ok, 'exact checks failed: nothing emitted'
        tag, outdir = a.tag, a.outdir
        key = 'H'
        assert all(not L['chart'] for L in leaves.values())
        if 8 in leaves:
            assert same_lay_gb1(leaves[8]['ly']), 'degree-8 layout differs from PTMGb1.LAYg'
        files = []
        for d, L in sorted(leaves.items()):
            assert L['ly'].d == d and L['ly'].SC == 60 and L['ly'].s == 184
            lp = os.path.join(outdir, LAYS[d]['mod'] + '.lean')
            if d == 6 and not os.path.exists(lp):
                files.append(lay6_module(L['ly'], outdir))
            elif d == 10 and not os.path.exists(lp):
                files.append(lay_module_d(10, L['ly'], outdir))
            elif d == 12 and not os.path.exists(lp):
                files.append(lay12_module(L['ly'], outdir))
            if a.layok and d in (10, 12) and not os.path.exists(os.path.join(outdir, 'PTMF3Leaf_Lay%dok_v1.lean' % d)):
                files.append(layok_module(d, outdir))
        L0 = next(iter(leaves.values()))
        for L in leaves.values():
            assert L['sys2'].Fprog == L0['sys2'].Fprog and L['sys2'].Jprog == L0['sys2'].Jprog
            assert L['kprog'] == L0['kprog'] and L['KO'] == L0['KO'] and L['qs'] == L0['qs'] and L['dU'] == L0['dU']
        ch = chart_module(key, L0['sys2'], L0['kprog'], L0['KO'], L0['qs'], L0['dU'], outdir)
        if ch:
            files.append(ch)
        for d, L in sorted(leaves.items()):
            files.append(pins_module(tag, d, L['ly'], L['pins'], rec, src, outdir))
            files.append(tube_module(tag, L, key, src, outdir))
            files.append(tube_module(tag, L, key, src, outdir, fast=True))
            files.append(kill_module(tag, L, key, src, outdir))
        for f in files:
            print('WROTE %s %d bytes sha16 %s' % (f['path'], f['bytes'], f['sha16']), flush=True)
        out['files'] = files
    if a.json:
        with open(a.json, 'w') as f:
            json.dump(out, f, default=str, indent=1)
    return 0 if ok else 1

if __name__ == '__main__':
    sys.exit(main())
