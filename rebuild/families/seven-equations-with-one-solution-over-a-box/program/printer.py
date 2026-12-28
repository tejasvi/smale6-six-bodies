#!/usr/bin/env python3
"""prod_emit_v2 (2026-12-18) = prod_emit_v1 with (a) a STRING batch id (letters + digits, e.g. B0001, B0001r, B0001a),
(b) the literal helpers inlined (identical formats to f2_lean_emit_v1.li / lpair / lpairs2 and f2_slot_emit_v1.lhull; no heavy imports),
(c) a per-module line map (first source line of every c<i> block) for failure attribution, (d) a per-batch manifest file.
Modules per batch id X:
  HoTMP1.Prod.Cert<X>V1  c<i>_pc / h / x0 / y0 / rR / rI / nw / ck / ok / root  (Krawczyk, decide +kernel)
  HoTMP1.Prod.Slot<X>V1  c<i>_hs / hk / hok / plain / single               (slotB2 + single2 over PlainF2R<T>V2)
  HoTMP1.Prod.Fin<X>V1   c<i>_final := c<i>_single (ISO23B.rows<T>_v3 hs S) (ISO23B.quart<T>_v3 hs S) and the singleReal facts
  HoTMP1.Prod.Real<X>V1  c<i>_real : M1LA.RealizesN c<i>_final.toSlot (M1LA.factRec c<i>_pc c<i>_h c<i>_HD c<i>_A2D .none)
usage: prod_emit_v2.py BATCH_JSONL X OUT_SRC_DIR MANIFEST_TSV MAP_JSON
  MANIFEST_TSV (written, one line per cert): cid leaf k2 k3 root label fam cert_mod slot_mod fin_mod real_mod cname W cfg pc h HD A2D
  MAP_JSON (written): {"Cert": [first line of c0 block, ...], "Slot": [...], "Fin": [...], "Real": [...]} (1-based source lines)"""
import json
import os
import re
import sys

TAG = {'C': 'C', 'D1_12': 'D112', 'D2_12': 'D112', 'D1_13': 'D113', 'D2_13': 'D113', 'B': 'B', 'Ewu': 'Ewu'}
KITNS = {160: 'MixTMKits5', 192: 'MixTMKitsW192'}
KITLOK = {160: 'MixTMKitLok160V1', 192: 'MixTMKitLok192V1'}
HDR = ['set_option autoImplicit false', 'set_option maxRecDepth 100000', '']


def li(xs):
    return '[' + ', '.join('(%d)' % x for x in xs) + ']'


def lpair(xs):
    return '[' + ', '.join('((%d), (%d))' % (a, b) for a, b in xs) + ']'


def lpairs2(rows):
    return '[' + ', '.join(lpair(r) for r in rows) + ']'


def lhull(hs):
    return '[' + ', '.join('(%d, (%d), (%d), %d, %d, %d)' % tuple(d) for d in hs) + ']'


def nzpos(fam):
    nz = [1, 2, 6, 7] + ([8, 9] if TAG[fam] in ('C', 'D112', 'D113') else [])
    pos = [8] if TAG[fam] in ('B', 'Ewu') else []
    return nz, pos


def hd_a2d(hs):
    a = hs[0]
    return [list(map(int, d)) for d in hs[1:6]], [int(a[1]), int(a[2]), int(a[3]), int(a[4]), int(a[5])]


def write(outdir, mod, lines):
    path = os.path.join(outdir, *mod.split('.')) + '.lean'
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w') as fo:
        fo.write('\n'.join(lines) + '\n')


def main():
    src, k, outdir, man, mapf = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5]
    if not re.fullmatch(r'[A-Za-z][A-Za-z0-9]*', k):
        raise SystemExit('bad batch id %r' % k)
    recs = [json.loads(x) for x in open(src) if x.strip()]
    if not recs:
        raise SystemExit('empty batch')
    Ws = {r['W'] for r in recs}
    if len(Ws) != 1:
        raise SystemExit('batch must have one W, got %s' % sorted(Ws))
    W = Ws.pop()
    kns = KITNS[W]
    cm, sm, fm, rm = ('HoTMP1.Prod.%s%sV1' % (x, k) for x in ('Cert', 'Slot', 'Fin', 'Real'))
    tags = sorted({TAG[r['fam']] for r in recs})
    progs = ['HoTMP1.ProgF2R%sV1' % t for t in tags]
    plains = ['HoTMP1.PlainF2R%sV2' % t for t in tags]
    lmap = {'Cert': [], 'Slot': [], 'Fin': [], 'Real': []}
    # ---- Cert
    L = ['import MixTMCheckV1', 'import MixTMCoreV6', 'import %s' % KITLOK[W]] + ['import %s' % p for p in progs] + [''] + HDR
    L += ['/-! # %s (hoTMpilot1, py/prod_emit_v2.py): %d ISO23 F2R certificates (W %d). c<i>_root = MixTMS.checkE_concl. -/' % (cm, len(recs), W), '',
          'namespace %s' % cm, '', 'open MixTM5 MixTMC6 MixTMS %s' % kns, '']
    for i, r in enumerate(recs):
        cd, yd, gR, gM = r['cfg']
        nu = len(r['x0'])
        pm = 'HoTMP1.ProgF2R%sV1' % TAG[r['fam']]
        c = 'c%d' % i
        lmap['Cert'].append(len(L) + 1)
        L += ['-- cid %s leaf %s grid %s root %s label %s fam %s depth %s prog %s' % (r['cid'], r['leaf'], r['grid'], r['root'], r['label'], r['fam'],
                                                                                 r.get('depth'), r.get('prog_sha16')),
              'noncomputable def %s_pc : List Int := %s' % (c, li(r['pc'])),
              'noncomputable def %s_h : List Int := %s' % (c, li(r['h'])),
              'noncomputable def %s_x0 : List (Int × Int) := %s' % (c, lpair(r['x0'])),
              'noncomputable def %s_y0 : List (List (Int × Int)) := %s' % (c, lpairs2(r['y0'])),
              'noncomputable def %s_rR : List Nat := %s' % (c, li(r['rR'])),
              'noncomputable def %s_rI : List Nat := %s' % (c, li(r['rI'])),
              'noncomputable def %s_nw : List CT × List (List CT) := newton Ks 3 %d %d %d %s_pc %s_h %s_x0 %s_y0 %s.prog %s.out' % (c, nu, cd, yd, c, c, c, c, pm, pm),
              'noncomputable def %s_ck : Bool := checkE K%d K%d K%d K%d K%d_lok K%d_lok 3 %d %s.prog %s.out %s_pc %s_h %s_rR %s_rI %s_nw.1 %s_nw.2' % (
                  c, gR, gM, cd, yd, gR, gM, nu, pm, pm, c, c, c, c, c, c),
              'set_option maxHeartbeats 0 in', 'theorem %s_ok : %s_ck = true := by decide +kernel' % (c, c),
              'theorem %s_root : ∀ q, InBox q → KrawConcl K%d K%d 3 %d %s.prog %s.out %s_pc %s_h %s_rR %s_rI %s_nw.1 q :=' % (c, gR, cd, nu, pm, pm, c, c, c, c, c),
              '  checkE_concl K%d K%d K%d K%d K%d_lok K%d_lok rfl rfl 3 %d %s.prog %s.out %s.prog_ok %s_pc %s_h %s_rR %s_rI %s_nw.1 %s_nw.2 %s_ok' % (
                  gR, gM, cd, yd, gR, gM, nu, pm, pm, pm, c, c, c, c, c, c, c), '']
    L += ['end %s' % cm, ''] + ['#print axioms %s.c%d_root' % (cm, i) for i in range(len(recs))]
    write(outdir, cm, L)
    # ---- Slot
    L = ['import HoTMP1.F2RSingleV2', 'import %s' % cm] + ['import %s' % p for p in plains] + [''] + HDR
    L += ['/-! # %s (hoTMpilot1, py/prod_emit_v2.py): V2 slots (single2) of %s -/' % (sm, cm), '', 'namespace %s' % sm, '',
          'open MixTM5 MixTMC6 MixTMS %s MixHoTM.V0 MixHoTM.Sem MixHoTM.Chk MixHoTM.KEval HoTMP1.F2RSingleV1 HoTMP1.F2RSingleV2' % kns, '']
    for i, r in enumerate(recs):
        cd, yd, gR, gM = r['cfg']
        nu = len(r['x0'])
        hs = [tuple(d) for d in r['hs']]
        nz, pos = nzpos(r['fam'])
        Cm = '%s.c%d' % (cm, i)
        Pm = 'HoTMP1.ProgF2R%sV1' % TAG[r['fam']]
        Lm = 'HoTMP1.PlainF2R%sV2' % TAG[r['fam']]
        c = 'c%d' % i
        n = len(hs)
        nzs, poss = ', '.join(map(str, nz)), ', '.join(map(str, pos))
        lmap['Slot'].append(len(L) + 1)
        L += ['-- cid %s fam %s' % (r['cid'], r['fam']),
              'noncomputable def %s_hs : List HullD := %s' % (c, lhull(hs)),
              'noncomputable def %s_hk : Bool := slotB2 K%d K%d K%d K%d_lok %s_pc %s_h %s_rR %s_rI %s_nw.1 %s.pprog %s_hs [%s] [%s]' % (
                  c, gR, gM, cd, gM, Cm, Cm, Cm, Cm, Cm, Lm, c, nzs, poss),
              'set_option maxHeartbeats 0 in', 'theorem %s_hok : %s_hk = true := by decide +kernel' % (c, c),
              'theorem %s_plain : plainOf %s.pprog %s_hs = %s.plainW := by' % (c, Lm, c, Lm), '  funext z k', '  match k with']
        L += ['  | %d => rfl' % kk for kk in range(n)] + ['  | k + %d => rfl' % n]
        prem = ('∀ (ρ2 ρ3 s : ℝ) (z : Nat → ℂ), 0 < ρ2 → 0 < ρ3 → 0 < s → (∀ i < %d, rget (ceval (envOf 3 %d (parC ρ2 ρ3 s) z) %s.prog) (%s.out.getD i 0) = 0) → '
                '(∀ c < %s_hs.length, (rectD K%d.S (%s_hs.getD c d0)).mem (%s.plainW z c)) → (∀ c ∈ [%s], %s.plainW z c ≠ 0) → (∀ c ∈ ([%s] : List ℕ), 0 < (%s.plainW z c).re) → ' % (
                    nu, nu, Pm, Pm, c, gM, c, Lm, nzs, Lm, poss, Lm))
        hrows = '(hrows : %sC1PL.MixPlainRows C1PL.Cls.mix1 ρ2 ρ3 (s ^ 3) (%s.plainW z))' % (prem, Lm)
        hquart = ('(hquart : %s%s.plainW z 0 ^ 2 * C1PL.PP C1PL.Cls.mix1 ρ2 (s ^ 3) (%s.plainW z 0) ^ 2 + (ρ2 : ℂ) * C1PL.PP C1PL.Cls.mix1 ρ2 (s ^ 3) (%s.plainW z 0) ^ 2 + '
                  '(ρ3 : ℂ) ^ 3 * %s.plainW z 0 ^ 2 * C1PL.cc C1PL.Cls.mix1 (s ^ 3) ^ 2 = 0)' % (prem, Lm, Lm, Lm, Lm))
        L += ['noncomputable def %s_single %s %s : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=' % (c, hrows, hquart),
              '  single2 C1PL.Cls.mix1 K%d K%d K%d K%d K%d_lok K%d_lok rfl rfl %s.prog %s.out %s.prog_ok %s_pc %s_h %s_rR %s_rI %s_nw.1 %s_nw.2 %s_ok' % (
                  gR, gM, cd, yd, gR, gM, Pm, Pm, Pm, Cm, Cm, Cm, Cm, Cm, Cm, Cm),
              '    %s.pprog %s.pprog_ok %s.pprog_np %s_hs [%s] [%s] %s_hok' % (Lm, Lm, Lm, c, nzs, poss, c),
              '    (by rw [%s_plain]; exact hrows) (by rw [%s_plain]; exact hquart)' % (c, c), '']
    L += ['end %s' % sm, ''] + ['#print axioms %s.c%d_single' % (sm, i) for i in range(len(recs))]
    write(outdir, sm, L)
    # ---- Fin
    L = ['import %s' % sm, 'import HoTMP1.FinSupV1', 'import HoTMP1.FinBoxV1', 'import ISO23B.HoBrCV3', 'import ISO23B.HoBrFamV3', ''] + HDR
    L += ['/-! # %s (hoTMpilot1, py/prod_emit_v2.py): FINAL SingleCerts of %s + the M1LA.singleReal facts -/' % (fm, sm), '', 'namespace %s' % fm, '',
          'open MixTM5 MixTMC6 MixTMS %s MixHoTM.V0 MixHoTM.Sem MixHoTM.Chk MixHoTM.KEval HoTMP1.F2RSingleV1 HoTMP1.F2RSingleV2 HoTMP1.FinSupV1' % kns, '']
    for i, r in enumerate(recs):
        cd, yd, gR, gM = r['cfg']
        X = TAG[r['fam']]
        c = 'c%d' % i
        S = '%s.c%d' % (sm, i)
        Cc = '%s.c%d' % (cm, i)
        lmap['Fin'].append(len(L) + 1)
        L += ['noncomputable def %s_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=' % c,
              '  %s_single (ISO23B.rows%s_v3 %s_hs K%d.S) (ISO23B.quart%s_v3 %s_hs K%d.S)' % (S, X, S, gM, X, S, gM),
              'noncomputable def %s_pc : List ℤ := %s_pc' % (c, Cc), 'noncomputable def %s_h : List ℤ := %s_h' % (c, Cc),
              'noncomputable def %s_HD : List HullD := hdOf %s_hs' % (c, S), 'noncomputable def %s_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf %s_hs' % (c, S),
              'theorem %s_box : %s_final.box = boxc 64 %s_pc %s_h := rfl' % (c, c, c, c),
              'theorem %s_boxOK : M1LA.boxOK %s_pc %s_h = true := by decide +kernel' % (c, c, c),
              'theorem %s_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH %s_pc %s_h).mem ρ2 ρ3 s → %s_final.box ρ2 ρ3 (s ^ 3) := by' % (c, c, c, c),
              '  rw [%s_box]' % c, '  exact HoTMP1.FinBoxV1.hbox_boxc %s_pc %s_h %s_boxOK' % (c, c, c),
              'theorem %s_hH : ∀ c, 1 ≤ c → c ≤ 5 → %s_final.H c = some (rectD 64 (%s_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by' % (c, c, c),
              '  intro c h1 h5', '  match c, h1, h5 with', '  | 0, h1, _ => exact absurd h1 (by decide)'] + ['  | %d, _, _ => rfl' % j for j in range(1, 6)] + [
              '  | n + 6, _, h5 => exact absurd h5 (by omega)',
              'theorem %s_hA2 : %s_final.A2 = rectOf 64 %s_A2D.1 %s_A2D.2.1 %s_A2D.2.2.1 %s_A2D.2.2.2.1 %s_A2D.2.2.2.2 := rfl' % (c, c, c, c, c, c, c),
              'theorem %s_htyp : %s_final.typ = .none := rfl' % (c, c),
              'theorem %s_hok : M1LA.factRecOK %s_pc %s_h %s_HD %s_A2D = true := by decide +kernel' % (c, c, c, c, c), '']
    L += ['end %s' % fm, ''] + ['#print axioms %s.c%d_hbox' % (fm, i) for i in range(len(recs))]
    write(outdir, fm, L)
    # ---- Real
    L = ['import %s' % fm, 'import M1LA.SingleReal', ''] + HDR
    L += ['/-! # %s (hoTMpilot1, py/prod_emit_v2.py): the certificates of %s REALIZE their static records -/' % (rm, fm), '', 'namespace %s' % rm, '',
          'open %s' % fm, '']
    for i in range(len(recs)):
        c = 'c%d' % i
        lmap['Real'].append(len(L) + 1)
        L += ['theorem %s_real : M1LA.RealizesN %s_final.toSlot (M1LA.factRec %s_pc %s_h %s_HD %s_A2D .none) :=' % (c, c, c, c, c, c),
              '  M1LA.singleReal %s_final %s_pc %s_h %s_HD %s_A2D .none %s_hbox %s_hH %s_hA2 %s_htyp %s_hok' % (c, c, c, c, c, c, c, c, c, c), '']
    L += ['end %s' % rm, ''] + ['#print axioms %s.c%d_real' % (rm, i) for i in range(len(recs))]
    write(outdir, rm, L)
    with open(man, 'w') as fo:
        for i, r in enumerate(recs):
            HD, A2D = hd_a2d([tuple(d) for d in r['hs']])
            fo.write('\t'.join([r['cid'], r['leaf'], str(r['grid'][0]), str(r['grid'][1]), str(r['root']), str(r['label']), r['fam'], cm, sm, fm, rm,
                                'c%d' % i, str(W), json.dumps(r['cfg']), json.dumps(r['pc']), json.dumps(r['h']), json.dumps(HD), json.dumps(A2D)]) + '\n')
    with open(mapf, 'w') as fo:
        json.dump(lmap, fo)
    print(json.dumps(dict(batch=k, certs=len(recs), W=W, cert=cm)))


if __name__ == '__main__':
    main()
