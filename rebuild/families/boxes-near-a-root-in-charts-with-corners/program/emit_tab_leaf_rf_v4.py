"""writes the Lean texts of one box from its record (EMIT_VERSION: the name in the head of the last file)"""
import json
import os
import sys


def hexlit(h):
    if isinstance(h, int):
        return '(nathex%% "%x")' % h
    h = h[2:] if h.startswith('0x') else h
    return '(nathex%% "%s")' % h


def pair(p):
    return '(%s, %s)' % (hexlit(p[0]), hexlit(p[1]))


def ke(e):
    t = e[0]
    if t == 'out':
        return '(.out %d)' % int(e[1])
    if t == 'conj':
        return '(.conj %s)' % ke(e[1])
    if t == 'mul':
        return '(.mul %s %s)' % (ke(e[1]), ke(e[2]))
    raise ValueError('KE ' + repr(e))


def ka(a):
    t = a[0]
    if t == 'ge':
        return '.ge %s %d' % (ke(a[1]), int(a[2]))
    if t == 'lt':
        return '.lt %s %s %d %d' % (ke(a[1]), ke(a[2]), int(a[3]), int(a[4]))
    if t in ('imNe', 'reNeg', 'reNegS'):
        return '.%s %s' % (t, ke(a[1]))
    if t == 'ltQ':
        return '.ltQ %s %s %d %d %d' % (ke(a[1]), ke(a[2]), int(a[3]), int(a[4]), int(a[5]))
    raise ValueError('KA ' + repr(a))


def key(q):
    return '(%s, %s, (nat_lit %d), (nat_lit %d))' % (hexlit(q[0]), hexlit(q[1]), int(q[2]), int(q[3]))


def tubec(r):
    cen = '[' + ', '.join(pair(p) for p in r['cen']) + ']'
    rad = '[' + ', '.join(str(int(x)) for x in r['rad']) + ']'
    Y = '[' + ', '.join('[' + ', '.join(pair(p) for p in row) + ']' for row in r['Y']) + ']'
    seed = '[' + ', '.join(pair(p) for p in (r.get('seed') or [])) + ']'
    atoms = '[' + ', '.join(ka(a) for a in (r.get('atoms') or [])) + ']'
    keys = '[' + ', '.join(key(q) for q in (r.get('keys') or [])) + ']'
    return '⟨%d, %s, %s, %s, %s, %s, %s⟩' % (int(r['kind']), cen, rad, Y, seed, atoms, keys)


def write_f(path, text):
    import os
    if os.path.exists(path) and open(path).read() == text:
        return
    with open(path, 'w') as f:
        f.write(text)


def main():
    js, mod, tab, tabkt, ktc, ktcmod, eqmod, LAY, laymod, ch_s, outdir = sys.argv[1:12]
    sepg = int(sys.argv[12]) if len(sys.argv) > 12 else 1800
    USE_N2 = len(sys.argv) > 13 and sys.argv[13] == 'N2'
    USE_N = USE_N2 or (len(sys.argv) > 13 and sys.argv[13] == 'N')
    ch = int(ch_s)
    os.makedirs(outdir, exist_ok=True)
    PFX = os.environ.get('EMIT_PFX', 'TSW1L')
    VERSION = os.environ.get('EMIT_VERSION', 'emit_tab_leaf_rf_v4.py')
    ns = f'{PFX}.{mod}'

    d = json.load(open(js))
    R = d['roots']['1']
    tubes = [t['rec'] for t in R['tubes']]
    K = len(tubes)
    assert K == 120, f'expected 120 tubes, got {K}'
    assert R['utube']['ok'] and R['utube']['rec'] is not None, 'u-tube not ok'
    cs = [int(x) for x in d['box']['cs']]
    hs = [int(x) for x in d['box']['hs']]

    ksm = [[0] * K for _ in range(K)]
    knm = [[0] * K for _ in range(K)]
    sgm = [[False] * K for _ in range(K)]
    seen = set()
    for (i, j, k) in R['pairs']:
        i, j = min(int(i), int(j)), max(int(i), int(j))
        ksm[i][j] = int(k)
        seen.add((i, j))
    for (i, j, k, sg) in R['quads']:
        i, j = min(int(i), int(j)), max(int(i), int(j))
        knm[i][j] = int(k)
        sgm[i][j] = bool(sg)
    missing = [(i, j) for i in range(K) for j in range(i + 1, K) if (i, j) not in seen]
    assert not missing, f'pairs missing: {len(missing)}'

    mat = lambda M, f: '[' + ',\n  '.join('[' + ', '.join(f(x) for x in row) + ']' for row in M) + ']'
    src = f'import PTMCore1.RBCoreV2\nimport {laymod}\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\n\n'
    src += f'/-! # {ns}RecV1 (tsatW1 emit_tab_leaf_rf_v2.py): {os.path.basename(js)} ({K} class records + 1 u-tube). -/\n\n'
    src += f'namespace {ns}\n\nopen PTM PTMCore1\n\n'
    src += 'def CS : List Int := [%s]\n' % ', '.join(
        '(Int.ofNat (nat_lit %d))' % c if c >= 0 else '(Int.negSucc (nat_lit %d))' % (-c - 1) for c in cs)
    src += 'def HS : List Nat := [%s]\n\n' % ', '.join('(nat_lit %d)' % h for h in hs)
    src += f'theorem box_ok : boxB {LAY} CS HS = true := by decide +kernel\n\n'
    src += f'noncomputable def RU : TubeC := {tubec(R["utube"]["rec"])}\n\n'
    for i, r in enumerate(tubes):
        src += f'noncomputable def RC{i} : TubeC := {tubec(r)}\n\n'
    src += 'noncomputable def R : List TubeC := [%s]\n\n' % ', '.join(f'RC{i}' for i in range(K))
    src += f'def KSM : List (List Nat) := {mat(ksm, str)}\n\n'
    src += f'def KNM : List (List Nat) := {mat(knm, str)}\n\n'
    src += 'def SGM : List (List Bool) := %s\n\n' % mat(sgm, lambda b: 'true' if b else 'false')
    src += f'end {ns}\n'
    write_f(os.path.join(outdir, f'{mod}RecV1.lean'), src)

    PS = f'(pins {LAY} CS HS)'
    chunks = [(a, min(ch, K - a)) for a in range(0, K, ch)]
    for c, (a, k) in enumerate(chunks):
        s = f'import {PFX}.{mod}RecV1\nimport {ktcmod}\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'
        s += f'namespace {ns}\n\nopen PTM PTMCore1\n\n'
        for i in range(a, a + k):
            s += f'theorem t{i} : chunkBC {LAY} {ktc} {PS} R {i} 1 = true := by decide +kernel\n\n'
        s += f'end {ns}\n\n'
        for i in range(a, a + k):
            s += f'#print axioms {ns}.t{i}\n'
        write_f(os.path.join(outdir, f'{mod}Ch{c}V1.lean'), s)

    groups, cur, cnt = [], [], 0
    for i in range(K):
        cur.append(i)
        cnt += K - 1 - i
        if cnt >= sepg:
            groups.append(cur)
            cur, cnt = [], 0
    if cur:
        groups.append(cur)
    for g, rows in enumerate(groups):
        s = f'import {PFX}.{mod}RecV1\nimport TSW1.SepRowsV1\nimport PTMCore1.LeafCoreV2\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'
        s += f'namespace {ns}\n\nopen PTM PTMCore1 SPSP1.D3PTM\n\n'
        s += f'theorem s{g} : TSW1.NPG.sepRB {LAY} (keysOfC {LAY} R) {K} KSM {rows[0]} {len(rows)} = true := by decide +kernel\n\n'
        s += f'end {ns}\n\n#print axioms {ns}.s{g}\n'
        write_f(os.path.join(outdir, f'{mod}Sep{g}V1.lean'), s)

    s = ''.join(f'import {PFX}.{mod}Ch{c}V1\n' for c in range(len(chunks)))
    s += ''.join(f'import {PFX}.{mod}Sep{g}V1\n' for g in range(len(groups)))
    s += f'import {eqmod}\n' + (('import TSW1.GlueNBGSRF2NV1\n' if USE_N2 else 'import TSW1.GlueNBGSRFNV1\n') if USE_N else '') + '\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'
    s += f'/-! # {ns}V1 (tsatW1 {VERSION}' + ((', LeafTabRF2 on GlueNBGSRF2NV1' if USE_N2 else ', re-normalised u-key glue GlueNBGSRFNV1') if USE_N else '') + f'): `reg` + `piece` (`RGK1.D3G.PieceC (LeadCoreS 1)`) of {os.path.basename(js)} -/\n\n'
    s += f'namespace {ns}\n\nopen PTM PTMCore1 SPSP1.D3PTM TSW1.NPG\n\n'
    s += f'theorem c0 : chunkBC {LAY} {ktc} {PS} R 0 0 = true := rfl\n\n'
    for i in range(K):
        s += f'theorem c{i + 1} : chunkBC {LAY} {ktc} {PS} R 0 {i + 1} = true := @chunkBC_cat {LAY} {ktc} {PS} R {i} 0 1 c{i} t{i}\n\n'
    s += f'theorem hlen : R.length = {K} := by decide +kernel\n\n'
    s += f'theorem chunk_all_c : chunkBC {LAY} {ktc} {PS} R 0 R.length = true := by\n  rw [hlen]\n  exact c{K}\n\n'
    s += f'theorem chunk_all : chunkBC {LAY} {tabkt} {PS} R 0 R.length = true := {eqmod_ns(eqmod)}.chunk_trans chunk_all_c\n\n'
    s += f'theorem tubeU_c : tubeBC {LAY} {ktc} {PS} RU = true := by decide +kernel\n\n'
    s += f'theorem tubeU_ok : tubeBC {LAY} {tabkt} {PS} RU = true := {eqmod_ns(eqmod)}.tube_trans tubeU_c\n\n'
    s += f'theorem side_ok : {"sideRFNB" if USE_N else "sideRFB"} {LAY} {tab}.nK {tab}.rfT {tab}.ukT R RU = true := by decide +kernel\n\n'
    s += f'theorem menu_ok : menuSideB {tab}.specM R = true := by decide +kernel\n\n'
    if USE_N2:
        s += f'theorem huA_ok : {tab}.uAtom ∈ (decTube {LAY} RU).atoms := by decide +kernel\n\n'
    KEYS = f'(keysOfC {LAY} R)'
    s += f'theorem r0 : TSW1.NPG.sepRB {LAY} {KEYS} {K} KSM 0 {len(groups[0])} = true := s0\n\n'
    cum = len(groups[0])
    for g in range(1, len(groups)):
        m_g = len(groups[g])
        s += (f'theorem r{g} : TSW1.NPG.sepRB {LAY} {KEYS} {K} KSM 0 {cum + m_g} = true :=\n'
              f'  @TSW1.NPG.sepRB_cat {LAY} {KEYS} {K} KSM {cum} 0 {m_g} r{g - 1} s{g}\n\n')
        cum += m_g
    assert cum == K
    s += f'theorem sep_ok : sepB {LAY} {KEYS} (pairsOf R.length KSM) = true := by\n  rw [hlen]\n  exact TSW1.NPG.sepB_pairsOf_of_rows r{len(groups) - 1}\n\n'
    s += f'theorem sepS_ok : sepSB {LAY} {KEYS} (quadsOf R.length KNM SGM) = true := by decide +kernel\n\n'
    s += f'theorem hks_ok : hksBGid R KSM KNM SGM {tab}.xdT {tab}.gidT = true := by decide +kernel\n\n'
    s += f'theorem hksc_ok : hkscBGid R KSM {tab}.ncT {tab}.gidT = true := by decide +kernel\n\n'
    s += f'theorem lay_ok : LayOK {LAY} := ⟨{LAY}_ok, by decide, by decide⟩\n\n'
    s += f'theorem count_ok : 120 ≤ R.length := by rw [hlen]\n\n'
    args = ('lay_ok rfl box_ok rfl R RU side_ok menu_ok chunk_all tubeU_ok rfl ' + ('huA_ok ' if USE_N2 else '')
            + 'KSM KNM SGM sep_ok sepS_ok hks_ok hksc_ok')
    s += f'noncomputable def reg :=\n  {("regOfTabRF2N" if USE_N2 else "regOfTabRFN") if USE_N else "regOfTabRF"} {tab} {args}\n\n'
    s += f'noncomputable def piece : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1) :=\n  {("pieceOfTabRF2N" if USE_N2 else "pieceOfTabRFN") if USE_N else "pieceOfTabRF"} {tab} {args} count_ok\n\n'
    s += f'end {ns}\n\n'
    for nm in ['box_ok', 'chunk_all', 'tubeU_ok', 'side_ok', 'menu_ok', 'sep_ok', 'sepS_ok', 'hks_ok', 'hksc_ok', 'reg', 'piece']:
        s += f'#print axioms {ns}.{nm}\n'
    write_f(os.path.join(outdir, f'{mod}V1.lean'), s)
    print(f'EMITTED {mod}: 1 Rec + {len(chunks)} Ch + {len(groups)} Sep + 1 top = {len(chunks) + len(groups) + 2} modules')


def eqmod_ns(eqmod):
    return eqmod


if __name__ == '__main__':
    main()
