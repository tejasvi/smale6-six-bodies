"""texts.py: the Lean files of one box, written from its records.
form M (packages NSF1M, QMM1M): a box on which every class has its own cover by tubes. <box>BaseV1 = box, tube of the common unknown, model of its centre, ranges of the keys, rules for the pairs;
  <box>Ch<c>V1 = tubes with their two checks; <box>V1 = the trees of the covers, the classes and the regular family G with its piece.
form L (packages NSF1L, QMM1L): a box on which each of the 120 classes is one tube. <box>RecV1 = records and pair tables; Ch<c> = tube checks; Sep<g> = separation of the keys; <box>V1 = the piece."""
import re
from fractions import Fraction

import tubes as T

W4 = {0: 'LF1', 1: 'LF2', 2: 'BF4', 3: 'XF6', 4: 'LF3X', 5: 'BF5X', 6: 'W'}
ALONE = 'set_option autoImplicit false\nset_option maxRecDepth 100000\n'
HEAD = ALONE + 'set_option maxHeartbeats 0\n\n'


def il(z): return '(Int.ofNat (nat_lit %d))' % z if z >= 0 else '(Int.negSucc (nat_lit %d))' % (-z - 1)
def nl(n): return '(nat_lit %d)' % n
def zl(xs): return '[' + ', '.join(il(x) for x in xs) + ']'
def ns(xs): return '[' + ', '.join(nl(x) for x in xs) + ']'
def hx(p): return '((nathex%% "%x"), (nathex%% "%x"))' % (T.encode(p[0]), T.encode(p[1]))


def record(r):
    """a tube as Lean text; r: kind, cen, rad, Y (polynomials), atoms (text), keys"""
    m = len(r['cen']); Y = ', '.join('[' + ', '.join(hx(p) for p in r['Y'][m * i:m * i + m]) + ']' for i in range(m))
    return '\u27e8%d, [%s], [%s], [%s], [], [%s], [%s]\u27e9' % (r['kind'], ', '.join(hx(p) for p in r['cen']), ', '.join(map(str, r['rad'])), Y, r['atoms'],
                                                          ', '.join('((nathex%% "%x"), (nathex%% "%x"), (nat_lit %d), (nat_lit %d))' % (T.encode(k[0]), T.encode(k[1]), k[2], k[3]) for k in r['keys']))


def quot(q):
    if q[0] == 'c': return '(.c %s %s)' % (il(q[1]), il(q[2]))
    if q[0] == 'a': return '(.add %s %s)' % (quot(q[1]), quot(q[2]))
    return '(.mulx %d %s)' % (q[1], quot(q[2]))


def tables(B):
    """names of the kind tables and of their modules for a box of form M"""
    c = B['chart']
    if any(B['kinds'][i] < 2 and '.imNe' in r['atoms'] for i, l in enumerate(B['leaves']) for r in l): t = ('MMCK.Tab%sT3.tab_n3d6su' % c, 'MMCK.Tab%sT3V1' % c)
    else: t = ('QMM1.NPG.TabQMM%sd6ZL.tab_n3d6su' % c, 'QMM1.TabQMM%sd6ZLV1' % c) if c[0] in 'AC' else ('QMM1.NPG.TabSUGQMM%sd6G2.tab_n3d6su' % c, 'QMM1.TabSUGQMM%sd6G2V1' % c)
    k = ('QMM1.KTCoreQMM%sZLV1' % c, 'QMM1.KTCoreQMM%sd6ZLEqV1' % c) if c[0] in 'AC' else ('QMM1.KTCoreQMM%sW2V1' % c, 'QMM1.KTCoreQMM%sd6G2EqV1' % c)
    return t + k


def form_m(B):
    """B: name, chart, js, cs, hs, rw, uq (e, g, q, d), u (record), kinds, trees, leaves (records with box), hull, rules, special, sizes, way, raw; yields (module, text)"""
    LAY = 'LAY_n3d6s184'; mod, chart, pk = B['name'], B['chart'], B.get('pack', 'NSF1M'); sp = pk + '.' + mod; tab, tabmod, kt, eq = tables(B); ktc = kt + '.KT'; TAB = tab + '.toLeafTabRF2'; kinds, L = B['kinds'], B['leaves']; n = len(kinds)
    op = 'open PTM PTMCore1 SPSP1.D3PTM TSW1.NPG NPKC2.MR\n\n'; X = {(i, j): (k, p) for i, j, k, p in B['special']}; XC = sorted({(c, k) for (i, j), (k, p) in X.items() for c in (i, j)}); at = lambda i: [i + 1 + j for j in range(n - i - 1)]

    def proof(r):
        if B['way'] == 'K': return 'MMCK.tb (MMCK.%s.K%d.chunk rfl (by decide +kernel))' % (chart, r['kind']), 'MMCK.%sK%dV1' % (chart, r['kind'])
        return {'V': 'FPTMD.tubeBC_of_V', 'U': 'FPTM.tubeBC_of_U'}[B['way']] + ' (by decide +kernel)', None
    lo, hi = ([str(Fraction(c + s * h, T.ONE)) for c, h in zip(B['cs'], B['hs'])] for s in (-1, 1))
    s = f'import PTMCore1.RBCoreV2\nimport PTMCore1.LayV1\nimport NPKC2.MultiResV{5 if X else 2}\n\n{HEAD}/-! # {sp}BaseV1 (npkCornMM2 emit_npk_mr_v2.py): {B["js"]}, chart {chart}, box {lo} to {hi}, {n} classes. -/\n\nnamespace {sp}\n\n{op}'
    u = B['uq']; s += f'def CS : List Int := {zl(B["cs"])}\ndef HS : List Nat := {ns(B["hs"])}\ndef RW : Nat := {nl(B["rw"])}\n\nnoncomputable def RU : TubeC := {record(B["u"])}\n\nnoncomputable def UQD : UQ := \u27e8{ns(u["e"])}, {zl(u["g"])}, {quot(u["q"])}, {nl(u["d"])}\u27e9\n\n'
    trip = lambda h: '(%s, %s, %s)' % (il(h[0]), il(h[1]), nl(h[2]))
    for i in range(n): s += f'noncomputable def H{i} : List (\u2124 \u00d7 \u2124 \u00d7 \u2115) := [%s]\n\n' % ', '.join(trip(h) for h in B['hull'][i])
    f = '((nat_lit %d), (nat_lit %d), %s)' if B['raw'] else '(%d, %d, %s)'; R = B['rules']
    s += 'noncomputable def RS : List (List (\u2115 \u00d7 \u2115 \u00d7 Bool)) := [%s]\n\n' % ',\n  '.join('[' + ', '.join(f % (R[(i, j)][0], R[(i, j)][1], 'true' if R[(i, j)][2] else 'false') for j in at(i)) + ']' for i in range(n))

    def ntree(i, k, t): return '(.leaf %s)' % trip(L[i][t[1]]['ks'][k]) if t[0] == 'L' else f'(.node {t[1]} {il(t[2])} {ntree(i, k, t[3])} {ntree(i, k, t[4])})'
    for i, k in XC: s += f'/-- hull of key {k} per tube of class {i} -/\nnoncomputable def N{i}_{k} : NT := {ntree(i, k, B["trees"][i])}\n\n'
    if X: s += 'def XS : List (\u2115 \u00d7 \u2115 \u00d7 \u2115) := [%s]\n\n' % ', '.join('(%d, %d, %d)' % (i, j, k) for (i, j), (k, p) in sorted(X.items()))
    yield mod + 'BaseV1', s + f'end {sp}\n'
    q = []

    def walk(i, t, lo, hi):
        if t[0] == 'L': q.append((i, t[1], lo, hi)); return
        walk(i, t[3], lo, f'(Function.update {hi} {t[1]} {il(t[2])})'); walk(i, t[4], f'(Function.update {lo} {t[1]} {il(t[2])})', hi)
    for i in range(n): walk(i, B['trees'][i], '(loA CS HS)', '(hiA CS HS)')
    side = lambda i: f'(sideN {LAY} ({TAB}.rfT {kinds[i]}) ({TAB}.ukT {kinds[i]}) ({TAB}.specM {kinds[i]}) UQD CS HS RW {kinds[i]} H{i})'; a = 0
    for c, z in enumerate(B['sizes']):
        body, imp = '', set()
        for i, j, lo_, hi_ in q[a:a + z]:
            r = L[i][j]; b = zl(r['cs']) + ' ' + ns(r['hs']); pf, im = proof(r); imp.add(im)
            body += f'noncomputable def R{i}_{j} : TubeC := {record(r)}\n\ntheorem t{i}_{j} : tubeBC {LAY} {ktc} (pins {LAY} {b}) R{i}_{j} = true := {pf}\n\ntheorem s{i}_{j} : (MT.leaf {b} R{i}_{j}).sideB {side(i)} {lo_} {hi_} = true := by decide +kernel\n\n'
            for i1, k in XC:
                if i1 == i: body += f'theorem n{i}_{k}_{j} : (MT.leaf {b} R{i}_{j}).keyB {LAY} {k} (.leaf {trip(r["ks"][k])}) = true := by decide +kernel\n\n'
        a += z; imps = 'import MMCK.TbV1\n' + ''.join('import %s\n' % x for x in sorted(imp)) if B['way'] == 'K' else 'import %s\n' % {'V': 'FPTMD.ChunkSoundV1', 'U': 'FPTM.EvalSoundV1'}[B['way']]
        yield f'{mod}Ch{c}V1', f'import {pk}.{mod}BaseV1\nimport {kt}\n{imps}import {tabmod}\n\n{HEAD}namespace {sp}\n\n{op}{body}end {sp}\n'
    assert a == len(q)
    upf, uim = proof(B['u']); XM = any(p == 'p' for k, p in X.values())
    s = ('import MMCK.CrossMV1\n' if XM else '') + ''.join(f'import {pk}.{mod}Ch{c}V1\n' for c in range(len(B['sizes']))) + (f'import MMCK.TbV1\nimport {uim}\n' if B['way'] == 'K' else '') + f'import {eq}\n' + ('import TSW1.GlueNBGSRF2NV1\n' if pk == 'NSF1M' else '') + f'\n{HEAD}namespace {sp}\n\n{op}'
    s += f'theorem lay_ok : LayOK {LAY} := \u27e8{LAY}_ok, by decide, by decide\u27e9\n\ntheorem box_ok : boxB {LAY} CS HS = true := by decide +kernel\n\ntheorem tubeU_c : tubeBC {LAY} {ktc} (pins {LAY} CS HS) RU = true := {upf}\n\n'
    s += f'theorem tubeU_ok : tubeBC {LAY} {TAB}.KT (pins {LAY} CS HS) RU = true := {eq}.tube_trans tubeU_c\n\ntheorem huA_ok : {TAB}.uAtom \u2208 (decTube {LAY} RU).atoms := by decide +kernel\n\n'
    s += f'theorem hq_ok : nearB {LAY} ((mkAll {LAY} (decTube {LAY} RU).cen).1.getD 0 zero) (UQD.mod {LAY} CS HS) 0 UQD.d = true := by decide +kernel\n\ntheorem uok : UOK {TAB} CS HS RU UQD := \u27e8lay_ok, rfl, box_ok, rfl, tubeU_ok, rfl, huA_ok, hq_ok\u27e9\n\n'
    def tree(i, t): return f'(.leaf {zl(L[i][t[1]]["cs"])} {ns(L[i][t[1]]["hs"])} R{i}_{t[1]})' if t[0] == 'L' else f'(.node {t[1]} {il(t[2])} {tree(i, t[3])} {tree(i, t[4])})'
    def psb(i, t): return f's{i}_{t[1]}' if t[0] == 'L' else f'(sideB_node {psb(i, t[3])} {psb(i, t[4])})'
    def pal(i, t): return f'({eq}.tube_trans t{i}_{t[1]})' if t[0] == 'L' else f'\u27e8{pal(i, t[3])}, {pal(i, t[4])}\u27e9'
    def pkb(i, k, t): return f'n{i}_{k}_{t[1]}' if t[0] == 'L' else f'(keyB_node {pkb(i, k, t[3])} {pkb(i, k, t[4])})'
    for i, t in enumerate(B['trees']): s += f'noncomputable def T{i} : MT := {tree(i, t)}\n\nnoncomputable def C{i} : Cls := \u27e8{kinds[i]}, H{i}, T{i}\u27e9\n\ntheorem k{i} : ClsChk {TAB} CS HS RW UQD C{i} := \u27e8by decide +kernel, {psb(i, t)}, {pal(i, t)}\u27e9\n\n'
    s += 'noncomputable def CL : List Cls := [%s]\n\n' % ', '.join(f'C{i}' for i in range(n)) + f'theorem all_ok : AllC (ClsChk {TAB} CS HS RW UQD) CL :=\n  \u27e8%s, trivial\u27e9\n\n' % ', '.join(f'k{i}' for i in range(n))
    if X:
        for i, k in XC: s += f'theorem q{i}_{k} : T{i}.keyB {LAY} {k} N{i}_{k} = true := {pkb(i, k, B["trees"][i])}\n\n'
        for p, ((i, j), (k, w)) in enumerate(sorted(X.items())):
            if w == 'p': s += f'theorem x{p}_c : MMCK.CM.crossM {LAY} {k} T{i} N{i}_{k} T{j} N{j}_{k} (loA CS HS) (fun _ => false) (hiA CS HS) = true := by decide +kernel\n\n'
            else: s += f'theorem x{p}_c : crossB N{i}_{k} N{j}_{k} (loA CS HS) (hiA CS HS) = true := by decide +kernel\n\n'
            s += f'theorem x{p} : SepY {TAB} CS HS (yOf CS HS C{i}) (yOf CS HS C{j}) {k} := {"MMCK.CM.sepY_of_crossM" if w == "p" else "sepY_of_cross"} lay_ok rfl rfl (chkY_of k{i}) (chkY_of k{j}) q{i}_{k} q{j}_{k} x{p}_c\n\n'
        s += f'theorem xs_ok : SepXS {TAB} CS HS (ysOf CS HS CL) XS :=\n  \u27e8%s, trivial\u27e9\n\n' % ', '.join(f'fun _ _ => x{p}' for p in range(len(X))) + 'theorem hsub_ok : subB CS HS CS HS = true := by decide +kernel\n\n'
        s += f'theorem pairs_ok : triG (pairX {TAB}.gidT {TAB}.ncT {TAB}.xdT XS) (mkL 0 (ysOf CS HS CL)) RS = true := by decide +kernel\n\n'
    else: s += f'theorem pairs_ok : triB (pairB {TAB}.gidT {TAB}.ncT {TAB}.xdT) (CL.map (fun c => (c.k, c.H))) RS = true := by decide +kernel\n\n'
    s += f'theorem hr_ok : RW \u2264 (decTube {LAY} RU).rad.getD 0 0 := by decide +kernel\n\n'
    s += f'theorem hH_ok : (ysOf CS HS CL).all (fun y => Nat.blt 0 y.c.H.length && Nat.blt 0 ({TAB}.ncT y.c.k)) = true := by decide +kernel\n\n' if X else f'theorem hH_ok : CL.all (fun c => Nat.blt 0 c.H.length && Nat.blt 0 ({TAB}.ncT c.k)) = true := by decide +kernel\n\n'
    s += f'/-- the leaf: {n} classes on the box `(CS, HS)` as a regular family without the order `m2 <= m3` -/\nnoncomputable def G := ' + (f'famXA {tab} uok hr_ok hsub_ok CL all_ok XS xs_ok RS pairs_ok' if X else f'famMRW {tab} uok hr_ok CL all_ok RS pairs_ok') + f'\n\ntheorem G_K : G.F.K = {n} := rfl\n\n'
    w = B.get('piece', 1) if n >= 120 else 0      # 0: only `piece`; 1, 2: also the ordinary piece type
    if n >= 120:
        s += '/-- all classes are there: the complete piece -/\nnoncomputable def piece : RGK1.D3G.PieceC (D3ASM1.Core.LeadCoreSU 1) := G.piece (by rw [G_K])\n\n'
        if w: s += '/-- %s -/\n' % ('', 'the ordinary piece type of the covers, the owner step and the router (NP-G MM: m2 < m3)', 'the same leaf in the ordinary piece type of the collar pieces')[w] + 'noncomputable def pieceS : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1) := G.F.piece (by rw [G_K])\n\n'
    yield mod + 'V1', s + f'end {sp}\n\n#print axioms {sp}.G\n#print axioms {sp}.G_K\n#print axioms {sp}.hH_ok\n' + (f'#print axioms {sp}.piece\n' if n >= 120 else '') + (f'#print axioms {sp}.pieceS\n' if w else '')


def form_l(B):
    """B: name, js, cs, hs, u, recs (120 records), ksm, knm, sgm (rows), names (tab, tabkt, ktc, ktcmod, eq, lay, laymod, extra), way '' / 'U' / 'V' / 'Q' (which form of the test), nc, per; yields (module, text)"""
    mod, pk = B['name'], B.get('pack', 'NSF1L'); sp = pk + '.' + mod; tab, tabkt, ktc, ktcmod, eq, LAY, laymod, extra = B['names']; K = len(B['recs']); V, U, Q = (B['way'] == x for x in 'VUQ'); g2 = B.get('glue', 2); nc = 'noncomputable ' if B['nc'] else ''
    mat = lambda M, f: '[' + ',\n  '.join('[' + ', '.join(f(x) for x in row) + ']' for row in M) + ']'; PS = f'(pins {LAY} CS HS)'; KEYS = f'(keysOfC {LAY} R)'
    s = f'import PTMCore1.RBCoreV2\nimport {laymod}\n\n{ALONE}\n/-! # {sp}RecV1 (tsatW1 emit_tab_leaf_rf_v2.py): {B["js"]} ({K} class records + 1 u-tube). -/\n\nnamespace {sp}\n\nopen PTM PTMCore1\n\n{nc}def CS : List Int := {zl(B["cs"])}\n{nc}def HS : List Nat := {ns(B["hs"])}\n\n'
    s += f'theorem box_ok : boxB {LAY} CS HS = true := by decide +kernel\n\nnoncomputable def RU : TubeC := {record(B["u"])}\n\n' + ''.join(f'noncomputable def RC{i} : TubeC := {record(r)}\n\n' for i, r in enumerate(B['recs']))
    s += 'noncomputable def R : List TubeC := [%s]\n\n' % ', '.join(f'RC{i}' for i in range(K)) + f'{nc}def KSM : List (List Nat) := {mat(B["ksm"], str)}\n\n{nc}def KNM : List (List Nat) := {mat(B["knm"], str)}\n\n{nc}def SGM : List (List Bool) := {mat(B["sgm"], lambda b: "true" if b else "false")}\n\nend {sp}\n'
    yield mod + 'RecV1', s
    per = B['per']; chunks = [(a, min(per, K - a)) for a in range(0, K, per)]
    for c, (a, k) in enumerate(chunks):
        s = f'import {pk}.{mod}RecV1\nimport {ktcmod}\n' + ('import FPTM.ChunkV1\n' if U else 'import FPTMD.ChunkV1\n' if V else 'import FPTM.EvalSoundV1\n' if Q else '') + f'\n{HEAD}namespace {sp}\n\nopen PTM PTMCore1\n\n'
        s += ''.join(f'theorem t{i} : ' + ('FPTMD.chunkBV' if V else 'FPTM.chunkBU' if U else 'chunkBC') + f' {LAY} {ktc} {PS} R {i} 1 = true := ' + ('FPTM.chunkBC_of_U (by decide +kernel)' if Q else 'by decide +kernel') + '\n\n' for i in range(a, a + k))
        yield f'{mod}Ch{c}V1', s + f'end {sp}\n\n' + ''.join(f'#print axioms {sp}.t{i}\n' for i in range(a, a + k))
    groups, cur, cnt = [], [], 0
    for i in range(K):
        cur.append(i); cnt += K - 1 - i
        if cnt >= 1800: groups.append(cur); cur, cnt = [], 0
    if cur: groups.append(cur)
    for g, rows in enumerate(groups):
        yield f'{mod}Sep{g}V1', f'import {pk}.{mod}RecV1\nimport TSW1.SepRowsV1\nimport PTMCore1.LeafCoreV2\n\n{HEAD}namespace {sp}\n\nopen PTM PTMCore1 SPSP1.D3PTM\n\ntheorem s{g} : TSW1.NPG.sepRB {LAY} {KEYS} {K} KSM {rows[0]} {len(rows)} = true := by decide +kernel\n\nend {sp}\n\n#print axioms {sp}.s{g}\n'
    s = ''.join(f'import {pk}.{mod}Ch{c}V1\n' for c in range(len(chunks))) + ''.join(f'import {pk}.{mod}Sep{g}V1\n' for g in range(len(groups))) + (f'import {extra}\n' if extra else '') + ('import FPTM.EvalSoundV1\n' if U or Q else 'import FPTMD.ChunkSoundV1\n' if V else '') + f'import {eq}\n' + ('', 'import TSW1.GlueNBGSRFNV1\n', 'import TSW1.GlueNBGSRF2NV1\n')[g2] + f'\n{HEAD}'
    s += f'/-! # {sp}V1 (tsatW1 emit_tab_leaf_rf_v4.py{('', ', re-normalised u-key glue GlueNBGSRFNV1', ', LeafTabRF2 on GlueNBGSRF2NV1')[g2]}): `reg` + `piece` (`RGK1.D3G.PieceC (LeadCoreS 1)`) of {B["js"]} -/\n\nnamespace {sp}\n\nopen PTM PTMCore1 SPSP1.D3PTM TSW1.NPG\n\ntheorem c0 : chunkBC {LAY} {ktc} {PS} R 0 0 = true := rfl\n\n'
    s += ''.join(f'theorem c{i + 1} : chunkBC {LAY} {ktc} {PS} R 0 {i + 1} = true := @chunkBC_cat {LAY} {ktc} {PS} R {i} 0 1 c{i} ' + (f'(FPTMD.chunkBC_of_V t{i})' if V else f'(FPTM.chunkBC_of_U t{i})' if U else f't{i}') + '\n\n' for i in range(K))
    s += f'theorem hlen : R.length = {K} := by decide +kernel\n\ntheorem chunk_all_c : chunkBC {LAY} {ktc} {PS} R 0 R.length = true := by\n  rw [hlen]\n  exact c{K}\n\ntheorem chunk_all : chunkBC {LAY} {tabkt} {PS} R 0 R.length = true := {eq}.chunk_trans chunk_all_c\n\n'
    s += f'theorem tubeU_c : tubeBC {LAY} {ktc} {PS} RU = true := ' + ('FPTMD.tubeBC_of_V (by decide +kernel)' if V else 'FPTM.tubeBC_of_U (by decide +kernel)' if U or Q else 'by decide +kernel') + f'\n\ntheorem tubeU_ok : tubeBC {LAY} {tabkt} {PS} RU = true := {eq}.tube_trans tubeU_c\n\n'
    s += f'theorem side_ok : {"sideRFNB" if g2 else "sideRFB"} {LAY} {tab}.nK {tab}.rfT {tab}.ukT R RU = true := by decide +kernel\n\ntheorem menu_ok : menuSideB {tab}.specM R = true := by decide +kernel\n\n' + (f'theorem huA_ok : {tab}.uAtom \u2208 (decTube {LAY} RU).atoms := by decide +kernel\n\n' if g2 == 2 else '')
    s += f'theorem r0 : TSW1.NPG.sepRB {LAY} {KEYS} {K} KSM 0 {len(groups[0])} = true := s0\n\n'; cum = len(groups[0])
    for g in range(1, len(groups)): z = len(groups[g]); s += f'theorem r{g} : TSW1.NPG.sepRB {LAY} {KEYS} {K} KSM 0 {cum + z} = true :=\n  @TSW1.NPG.sepRB_cat {LAY} {KEYS} {K} KSM {cum} 0 {z} r{g - 1} s{g}\n\n'; cum += z
    s += f'theorem sep_ok : sepB {LAY} {KEYS} (pairsOf R.length KSM) = true := by\n  rw [hlen]\n  exact TSW1.NPG.sepB_pairsOf_of_rows r{len(groups) - 1}\n\ntheorem sepS_ok : sepSB {LAY} {KEYS} (quadsOf R.length KNM SGM) = true := by decide +kernel\n\n'
    s += f'theorem hks_ok : hksBGid R KSM KNM SGM {tab}.xdT {tab}.gidT = true := by decide +kernel\n\ntheorem hksc_ok : hkscBGid R KSM {tab}.ncT {tab}.gidT = true := by decide +kernel\n\ntheorem lay_ok : LayOK {LAY} := \u27e8{LAY}_ok, by decide, by decide\u27e9\n\ntheorem count_ok : 120 \u2264 R.length := by rw [hlen]\n\n'
    a = 'lay_ok rfl box_ok rfl R RU side_ok menu_ok chunk_all tubeU_ok rfl ' + ('huA_ok ' if g2 == 2 else '') + 'KSM KNM SGM sep_ok sepS_ok hks_ok hksc_ok'; w = ('RF', 'RFN', 'RF2N')[g2]
    s += f'noncomputable def reg :=\n  regOfTab{w} {tab} {a}\n\nnoncomputable def piece : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1) :=\n  pieceOfTab{w} {tab} {a} count_ok\n\nend {sp}\n\n'
    yield mod + 'V1', s + ''.join(f'#print axioms {sp}.{x}\n' for x in ('box_ok', 'chunk_all', 'tubeU_ok', 'side_ok', 'menu_ok', 'sep_ok', 'sepS_ok', 'hks_ok', 'hksc_ok', 'reg', 'piece'))
