"""The Lean texts of a chain of records."""
import interval_kit as G
import chain_search as Zg

SC = 2 ** 80
HDR = 'set_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'


def il(xs):
    return '[' + ', '.join(str(int(v)) for v in xs) + ']'


def rows_module_v2():
    """the shared module RefA1C.Z10RowsV2: rawRows / farRows (List CE), Fin 10 views rawRowsF / farRowsF, and the record
    constructors mkZ (raw + trivial chains) and mkF (far chains); every record's F is literally rawRows / farRows .getD i (.cst 0 0)."""
    s = 'import HA1.GK.KrawAA\n\n' + HDR
    s += ('/-! RefA1C.Z10RowsV2 (refA1cen1, py/z10_chain_emit_v1.py): shared rows of the Z10-native leg chains. rawRows = GrAStarFV1.rowsA along '
          'the leg in c (vars 0 = c, 1..10 = d0, d1, d2, d3, R01, R02, R03, R12, R13, R23), rows 0 / 7-9 x 75 (masses 75, 300, 25344 (1 + 99 c), '
          '25600 (1 + 99 c)); farRows = famsPref1 RefA1L.FarChartV1 rowsAsc (vars 1..10 = d0, tau, d2, d3, rho, R02, R03, R12, R13, R23; '
          'W = 1 + 99 c), rows 0 / 7-9 x 75. -/\n\n')
    s += 'namespace RefA1C.Z10RowsV2\n\nopen HA1.GK L8B.F1.Iv\n\n'
    for tag, rows in (('raw', Zg.raw_ce()), ('far', Zg.far_ce())):
        for i, f in enumerate(rows):
            s += 'def %sF%d : CE := %s\n\n' % (tag, i, G.ce_lean(f))
        s += 'def %sRows : List CE := [%s]\n\n' % (tag, ', '.join('%sF%d' % (tag, i) for i in range(len(rows))))
        s += 'def %sRowsF : Fin 10 -> CE := fun i => %sRows.getD i.val (.cst 0 0)\n\n' % (tag, tag)
    for mk, tag in (('mkZ', 'raw'), ('mkF', 'far')):
        s += ('def %s (pc h : Int) (cR cI : List Int) (V : List (List Int)) (rR rI : List Int) (Y : List (List Int)) : KDataA where\n'
              '  k := 1\n  n := 10\n  F := fun i => %sRows.getD i (.cst 0 0)\n  pc := fun t => [pc].getD t 0\n  h := fun t => [h].getD t 0\n'
              '  cR := fun j => cR.getD j 0\n  cI := fun j => cI.getD j 0\n  V := fun a t => (V.getD a []).getD t 0\n'
              '  rR := fun j => rR.getD j 0\n  rI := fun j => rI.getD j 0\n  Y := fun a c => (Y.getD a []).getD c 0\n\n') % (mk, tag)
    s += 'end RefA1C.Z10RowsV2\n'
    return s


def chunk_module(base, rowsmod, mkname, k, recs, i0):
    s = 'import RefA1C.%s\n\n' % rowsmod + HDR
    s += '/-! RefA1C.%sC%d (refA1cen1): Z10 leg tube records %d..%d of chain %s (py/z10_chain_gen_v1.py + z10_chain_emit_v1.py) -/\n\n' % (
        base, k, i0, i0 + len(recs) - 1, base)
    s += 'namespace RefA1C.%s\n\nopen HA1.GK L8B.F1.Iv RefA1C.%s\n\n' % (base, rowsmod)
    for j, D in enumerate(recs):
        i = i0 + j
        s += 'noncomputable def R%d : KDataA := %s (%d) (%d) %s %s [%s] %s %s [%s]\n\n' % (
            i, mkname, D['pc'][0], D['h'][0], il(D['cR']), il(D['cI']), ', '.join(il(r) for r in D['V']), il(D['rR']), il(D['rI']),
            ', '.join(il(r) for r in D['Y']))
        s += 'theorem R%d_ok : R%d.kcheckA = true := by decide +kernel\n\n' % (i, i)
    s += 'end RefA1C.%s\n' % base
    return s


SYS = {'CChartV1': ('Z10Kb', 'Z10CChRowsV1', 'mkC', 'S'), 'A2SChartV1': ('Z10Sb', 'Z10A2SRowsV1', 'mkA', 'S'),
       'FarChartV2_A3_-i': ('Z10Qb', 'Z10Far2RowsV1', 'mkF3m', 'F'), 'FarChartV2_A3_+i': ('Z10Qb', 'Z10Far2RowsV1', 'mkF3p', 'F'),
       'FarChartV2_A2_-i': ('Z10Qb', 'Z10Far2RowsV1', 'mkF2m', 'F'), 'FarChartV2_A2_+i': ('Z10Qb', 'Z10Far2RowsV1', 'mkF2p', 'F')}
STMT_S = '∀ i ≤ m, 0 < (R i).pc 0 - (R i).h 0'
STMT_F = ('∀ i ≤ m, 0 < (R i).pc 0 - (R i).h 0 ∧ ((L8B.F1.Iv.SC : Int) * (|(R i).cR 0| + (R i).rR 0 + |(R i).cI 0| + (R i).rI 0) + '
          '(∑ t ∈ Finset.range (R i).k, |(R i).V 0 t| + ∑ t ∈ Finset.range (R i).k, |(R i).V ((R i).n + 0) t|) * (R i).h 0) * '
          '((R i).pc 0 + (R i).h 0) < (L8B.F1.Iv.SC : Int) ^ 3')


def check(recs, kind):
    if recs[0]['pc'][0] - recs[0]['h'][0] <= 0 or 1000 * (recs[0]['pc'][0] - recs[0]['h'][0]) > SC:
        return 'first slab start not in (0, 1/1000]'
    if recs[-1]['pc'][0] + recs[-1]['h'][0] != SC:
        return 'last slab end != 2^80 (s = 1)'
    for i in range(len(recs) - 1):
        if recs[i]['pc'][0] + recs[i]['h'][0] != recs[i + 1]['pc'][0] - recs[i + 1]['h'][0]:
            return 'touch %d' % i
    for i, D in enumerate(recs):
        pc, h = D['pc'][0], D['h'][0]
        if not pc - h > 0:
            return 'sidesS %d' % i
        if kind == 'F':
            lhs = (SC * (abs(D['cR'][0]) + D['rR'][0] + abs(D['cI'][0]) + D['rI'][0]) + (abs(D['V'][0][0]) + abs(D['V'][10][0])) * h) * (pc + h)
            if not lhs < SC ** 3:
                return 'sidesF %d' % i
    return None
