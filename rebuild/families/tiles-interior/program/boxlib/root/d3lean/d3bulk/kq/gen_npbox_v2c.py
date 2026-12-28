#!/usr/bin/env python3

import argparse
import hashlib
import json
import os
import sys

sys.set_int_max_str_digits(0)
S = 'BOXLIB'
K = S + '/d3lean/d3bulk/kq'
for _p in (K, S + '/d3lean/ptm/kill', S + '/d3np_adisc'):
    if _p not in sys.path:
        sys.path.insert(0, _p)
import gen_f3_leaf_v1 as GF
import gen_f3_leaf_v2 as V2
import gen_f3_v4probe_v1 as V4
import gen_npbox_v1 as N1

PV, R, KL, E = GF.PV, GF.R, GF.KL, GF.E
P = PV.P
SELF = hashlib.sha256(open(os.path.abspath(__file__), 'rb').read()).hexdigest()[:16]
LAYQ = {6: 'PTMF3Leaf.LAY6', 8: 'PTMGb1.LAYg'}
DECQ = {6: 'PTMF3Leaf.decP6', 8: 'PTMGb1.decP'}
LAYOK = {6: 'PTMF3Leaf.LAY6_ok', 8: 'PTMGb1.LAYg_ok'}
POLEC = {'12': 2, '13': 3, '23': 4}
KEYS_F3 = ['H', '12', '13', '23', '1213', '1223', '1323', '121323']
TABLES = {'H': dict(name='D3PTM.NP2.CTonlyH', mod='D3PTMNPBox_v2', keys=['H']),
          'F3': dict(name='D3PTM.NP2.CTF3', mod='D3PTMNPCharts_v1', keys=KEYS_F3)}

def key_of(chart):
    return ''.join(chart) or 'H'

def nz_idx(key):
    return [0, 1] + ([] if key == 'H' else [POLEC[key[k:k + 2]] for k in range(0, len(key), 2)])

def poles_lean(key):
    if key == 'H':
        return 'PTM.T4.P0'
    ps = [key[k:k + 2] for k in range(0, len(key), 2)]
    return '⟨%s, %s, %s⟩' % tuple('true' if p in ps else 'false' for p in ('12', '13', '23'))

def round_np(L, need_kill):

    ly = L['ly']
    SL, DEG = ly.s, V4.deg_map(ly)
    for li, (cE, yT, yK, sT, sK) in enumerate(V4.LADDER):
        cenD = [(V4.rnd_abs(a, SL, cE), V4.rnd_abs(b, SL, cE)) for a, b in L['cenD']]
        Ym, ok = [], True
        for row in L['Ym']:
            rr = []
            for m in row:
                mm, o = R.cm_mk(ly, V4.rnd_rel(m[0], SL, DEG, yT, yK), V4.rnd_rel(m[1], SL, DEG, yT, yK))
                ok = ok and o
                rr.append(mm)
            Ym.append(rr)
        seedD = [(V4.rnd_rel(a, SL, DEG, sT, sK), V4.rnd_rel(b, SL, DEG, sT, sK)) for a, b in L['seedD']]
        if not ok or not all(R.cm_mk(ly, *p)[1] for p in cenD):
            continue
        kr = PV.krawczyk(ly, L['sys2'], cenD, Ym, L['pins'], L['rad'])
        if kr['st'] != 'PASS':
            continue
        kd = V4.kill_data(L, cenD, seedD) if need_kill else None
        if need_kill and kd is None:
            continue
        Lr = dict(L)
        Lr.update(cenD=cenD, Ym=Ym, seedD=seedD, kd=kd, level=li, kr_v2=kr)
        return Lr
    return None

def classify(rec, cls_list, keys):
    tubes, notes = [], {}
    end = set(rec.get('end') or []) & set(rec.get('nod2') or [])
    for ci in cls_list:
        x = rec['results'][ci]
        if not x.get('ok'):
            notes[ci] = 'tube failed in production'
            continue
        key = key_of(tuple(x.get('chart') or ()))
        if key not in keys:
            notes[ci] = 'chart %s not in the table' % key
            continue
        if ci in end:
            notes[ci] = 'END (nod2)'
            continue
        try:
            L = GF.leaf_data(rec, ci)
        except AssertionError as e:
            notes[ci] = 'leaf_data: %s' % e
            continue
        if not (L['ob_same'] and L['kr_dsl']['st'] == 'PASS' and L['kr_v2']['st'] == 'PASS'):
            notes[ci] = 'tube re-check failed'
            continue
        need_kill = bool(L['okp'] and L['kd'][0] in (1, 3, 4) and L['kill_lean_mirror'])
        Lr = round_np(L, need_kill)
        if Lr is None and need_kill:
            Lr = round_np(L, False)
        if Lr is None:
            notes[ci] = 'no rounding level passes'
            continue
        ly = Lr['ly']
        nzi = nz_idx(key)
        if not all(KL.lo_ok(ly, R.cm_mk(ly, *Lr['cenD'][k])[0], Lr['rad'][k] + 1) for k in nzi):
            notes[ci] = 'nzOK fails'
            continue
        reg, rok = N1.outer(ly, Lr['cenD'], Lr['rad'])
        if not rok:
            notes[ci] = 'outer region guard fails'
            continue
        kill = 'u' if Lr['kd'] is not None else 'hand'
        tubes.append(dict(cls=ci, label=x.get('label', ci), d=L['d'], key=key, L=Lr, cenD=Lr['cenD'], rad=Lr['rad'],
                          reg=reg, kill=kill, kd=Lr['kd'], level=Lr['level']))
        print('CLASS %d d%d chart %s level %d kill %s: tube m %+.3e B %.4f | KData %s (record data %s, passing %s)' % (
            ci, L['d'], key, Lr['level'], kill, Lr['kr_v2']['margin'], Lr['kr_v2']['maxBrow'], Lr['kd'], L['kd'],
            L['kill_tests'].get('passing')), flush=True)
    return tubes, notes

def lean_batch(tag, d, ly, tubes, idx, src):
    lay = GF.LAYS[d]['lay']
    POS, CUM = V2.pos_of(ly)
    ns = 'PTMNPLeaf2.%s_d%d' % (tag, d)
    nm = 'PTMNPLeaf_%s_d%d_b%d_v2' % (tag, d, idx)
    keys = sorted(set(t['key'] for t in tubes))
    imps = ['PTMF3Leaf_%s_pins%d_v2' % (tag, d)] + ['PTMF3Leaf_Chart%s_v1' % k for k in keys] + ['PTMDotF_v1',
                                                                                                'PTMKillCx_v1']
    L = ['\n'.join('import %s' % m for m in imps), '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '',
         '/-! F3 class leaves of disc `%s` at degree %d, batch %d (`%s.lean`, generated by gen_npbox_v2.py %s from %s):' % (
             tag, d, idx, nm, SELF, src),
         'classes %s. Data rounded on the v4 ladder as PTMPack records, fused tube check `C<i>_ok` and its' % (
             ', '.join('%d (%s)' % (t['cls'], t['key']) for t in tubes)),
         'tube_of_leafF form `C<i>_tubeT`, kill leaves `C<i>_kill`. -/', '', 'namespace %s' % ns, '',
         'open PTMGb1 PTMF3Leaf PTMF3Leaf.%s_d%dv2' % (tag, d), '', 'noncomputable section', '']
    for t in tubes:
        Ld, c, k = t['L'], 'C%d' % t['cls'], t['key']
        n = len(Ld['cenD'])
        assert n == 5 and len(Ld['Ym']) == n and all(len(row) == n for row in Ld['Ym'])
        cenR = V2.enc_pairs_gated(ly, POS, CUM, Ld['cenD'])
        YR = V2.enc_pairs_gated(ly, POS, CUM, [(m[0], m[1]) for row in Ld['Ym'] for m in row])
        L += ['noncomputable def %s_cenR : List Nat := %s' % (c, V2.nats(cenR)),
              'noncomputable def %s_cen : List (Int × Int) := PTM.Pack.pairs %s.s POS%d %d %s_cenR' % (c, lay, d, n, c),
              'noncomputable def %s_rad : List Nat := [%s]' % (c, ', '.join(E.nat(r) for r in Ld['rad'])),
              'noncomputable def %s_YR : List Nat := %s' % (c, V2.nats(YR)),
              'noncomputable def %s_Y : List (List (Int × Int)) := PTM.Pack.rows %s.s POS%d %d %d %s_YR' % (
                  c, lay, d, n, n, c), '',
              'theorem %s_ok : PTM.tubeCheckF %s FP_%s FO_%s JP_%s JO_%s %s_cen %s_rad %s_Y %s [] = true := by' % (
                  c, lay, k, k, k, k, c, c, c, GF.PL),
              '  decide +kernel', '',
              'theorem %s_tubeT : PTM.tubeCheckF %s FP_%s FO_%s (PTM.diffP (Int.ofNat %s.ONE) %s_cen.length FP_%s).1' % (
                  c, lay, k, k, lay, c, k),
              '    (PTM.jacOut (PTM.diffP (Int.ofNat %s.ONE) %s_cen.length FP_%s).2 FO_%s %s_cen.length) %s_cen %s_rad %s_Y' % (
                  lay, c, k, k, c, c, c, c),
              '    %s [] = true := by' % GF.PL,
              '  have e1 : %s_cen.length = 5 := by decide +kernel' % c,
              '  have e2 : Int.ofNat %s.ONE = Int.ofNat (nat_lit %d) := rfl' % (lay, GF.ONE60),
              '  rw [e1, e2, JP_%s_eq, JO_%s_eq]' % (k, k), '  exact %s_ok' % c, '']
        if t['kill'] == 'u':
            seedR = V2.enc_pairs_gated(ly, POS, CUM, Ld['seedD'])
            tt, lM5, lL0, lNum = Ld['kd']
            L += ['noncomputable def %s_seedR : List Nat := %s' % (c, V2.nats(seedR)),
                  'noncomputable def %s_seed : List (Int × Int) := PTM.Pack.pairs %s.s POS%d %d %s_seedR' % (
                      c, lay, d, len(Ld['seedD']), c), '',
                  'theorem %s_kill : PTM.killCheckC %s DU KP_%s KO_%s %s_cen %s_rad %s %s_seed KQS_%s ⟨%d, %s, %s, %s⟩ = true := by'
                  % (c, lay, k, k, c, c, GF.PL, c, k, tt, E.nat(lM5), E.nat(lL0), E.nat(lNum)),
                  '  decide +kernel', '']
    L += ['end', '', 'end %s' % ns, '']
    L += ['#print axioms %s.C%d_tubeT' % (ns, t['cls']) for t in tubes]
    L += ['#print axioms %s.C%d_kill' % (ns, t['cls']) for t in tubes if t['kill'] == 'u']
    L.append('')
    return nm, L

def lean_box(tag, rec, pd, tubes, drops, batches, src, table):
    b = pd[min(pd)]['box']
    d0, d1 = min(pd), max(pd)
    tb = TABLES[table]
    imps = [tb['mod']] + ['PTMF3Leaf_%s_pins%d_v2' % (tag, d) for d in sorted(pd)] + batches
    L = ['\n'.join('import %s' % m for m in imps), '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '',
         '/-! NP box of F3 disc `%s` (`PTMNPBox_%s_v2.lean`, generated by gen_npbox_v2.py %s from %s): %d tubes' % (
             tag, tag, SELF, src, len(tubes)),
         '(layout groups d%d and d%d, charts %s) and %d handed-off labels; `BOX_ok : D3PTM.NP2.NPBoxOK %s BOX`. -/' % (
             d0, d1, ' '.join(sorted(set(t['key'] for t in tubes))), len(drops), tb['name']), '',
         'namespace PTMNPBox2.%s' % tag, '', 'noncomputable section', '']

    def cl(d, P_):
        ly = pd[d]['ly']
        return GF.cl_fn(ly, [ly.s * ly.idx(a) for a in ly.K])(P_)

    tl = []
    for t in tubes:
        g = 0 if t['d'] == d0 else 1
        ns = 'PTMNPLeaf2.%s_d%d' % (tag, t['d'])
        kv = ('D3PTM.NP2.KEvF.u ⟨%d, %s, %s, %s⟩' % tuple([t['kd'][0]] + [E.nat(v) for v in t['kd'][1:]])
              if t['kill'] == 'u' else 'D3PTM.NP2.KEvF.hand')
        seed = '%s.C%d_seed' % (ns, t['cls']) if t['kill'] == 'u' else '[]'
        tl.append('⟨%d, %s, %s.C%d_cen, %s.C%d_rad, %s.C%d_Y, %s, %s⟩' % (
            g, poles_lean(t['key']), ns, t['cls'], ns, t['cls'], ns, t['cls'], seed, kv))
    L.append('noncomputable def BOXT : List D3PTM.NP2.TubeF := [%s]' % ', '.join(tl))
    L.append('')
    L.append('noncomputable def BOXR : List (List D3PTM.Gb1.Disc) := [%s]' % ', '.join(
        '[%s]' % ', '.join('(%s, %s, %s, %s)' % (E.nat(q[0]), E.intl(q[1]), E.intl(q[2]), E.nat(q[3])) for q in t['reg'])
        for t in tubes))
    L.append('')
    sbs = {}
    for d in sorted(pd):
        sr, si = pd[d]['seedD']
        sbs[d] = '[%s (%s, %s)]' % (DECQ[d], cl(d, sr), cl(d, si))
    pn = {d: '[%s]' % ', '.join('PTMF3Leaf.%s_d%dv2.%s' % (tag, d, n) for n in ('PM1', 'PM2', 'PM3', 'PA', 'PB'))
          for d in pd}
    L += ['noncomputable def BOX : D3PTM.NP2.NPBox where', '  ly0 := %s' % LAYQ[d0], '  ly1 := %s' % LAYQ[d1],
          '  m1c := %d' % b['m1c'], '  m2c := %d' % b['m2c'],
          '  hq := %d' % b['hq'], '  acr := %d' % b['acr'], '  aci := %d' % b['aci'], '  raq := %d' % b['raq'],
          '  P0 := %s' % pn[d0], '  P1 := %s' % pn[d1], '  sb0 := %s' % sbs[d0], '  sb1 := %s' % sbs[d1],
          '  tubes := BOXT', '  oreg := BOXR', '  drops := [%s]' % ', '.join(E.nat(v) for v in drops), '']
    for g in (0, 1):
        L += ['theorem BOX_pins%d : D3PTM.NP2.PinsOK BOX %d where' % (g, g)]
        L += ['  %s := by decide +kernel' % f for f in ('len', 'pm1', 'pm2', 'pm3', 'pa', 'sbok', 'pbev', 'pb')]
        L.append('')
    n = len(tubes)

    def kterm(t):
        if t['kill'] == 'u':
            return 'D3PTM.NP2.killOKF_u rfl PTMNPLeaf2.%s_d%d.C%d_kill (by decide)' % (tag, t['d'], t['cls'])
        return 'D3PTM.NP2.killOKF_hand rfl'

    def cases(field, names):
        if n == 0:
            return ['  %s := by' % field, '    intro i hi', '    exact absurd hi (Nat.not_lt_zero i)']
        return ['  %s := by' % field, '    intro i hi', '    have hn : BOX.tubes.length = %d := rfl' % n,
                '    rw [hn] at hi', '    interval_cases i', '    exacts [%s]' % ', '.join(names)]

    L += ['theorem BOX_ok : D3PTM.NP2.NPBoxOK %s BOX where' % tb['name'],
          '  DF0 := PTM.digitFacts_of_layOK %s %s (by decide +kernel) (by decide +kernel)' % (LAYQ[d0], LAYOK[d0]),
          '  DF1 := PTM.digitFacts_of_layOK %s %s (by decide +kernel) (by decide +kernel)' % (LAYQ[d1], LAYOK[d1]),
          '  sc0 := rfl', '  sc1 := rfl', '  hq_pos := by decide', '  raq_pos := by decide',
          '  pins0 := BOX_pins0', '  pins1 := BOX_pins1', '  grp := by decide +kernel', '  clen := by decide +kernel']
    L += cases('tube', ['PTMNPLeaf2.%s_d%d.C%d_tubeT' % (tag, t['d'], t['cls']) for t in tubes])
    L += ['  nz := by decide +kernel']
    L += cases('kill', [kterm(t) for t in tubes])
    L += ['  reg := by decide +kernel', '  sep := by decide +kernel', '  count := by decide +kernel', '',
          'end', '', 'end PTMNPBox2.%s' % tag, '', '#print axioms PTMNPBox2.%s.BOX_ok' % tag, '']
    return L

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cmd', choices=['check', 'emit'])
    ap.add_argument('rec')
    ap.add_argument('tag', nargs='?')
    ap.add_argument('outdir', nargs='?')
    ap.add_argument('--cls', type=int, action='append', default=[])
    ap.add_argument('--table', choices=sorted(TABLES), default='H')
    ap.add_argument('--batch', type=int, default=8)
    ap.add_argument('--reuse-leaves', action='store_true', help='keep existing leaf batch modules of the same name')
    ap.add_argument('--json', default='')
    a = ap.parse_args()
    eb = PV.engine_check()
    print('gen_npbox_v2 sha16 %s | gen_npbox_v1 %s | gen_f3_leaf_v2 %s | gen_f3_v4probe_v1 %s | gen_f3_leaf_v1 %s | engine %s'
          % (SELF, N1.SELF, V2.SELF, V4.SELF, GF.SELF, 'OK' if not eb else 'MISMATCH %s' % eb), flush=True)
    rec = PV.load(a.rec)
    src = os.path.relpath(a.rec, S)
    lay = rec['layout']
    degs = sorted(dict.fromkeys([int(lay['d1']), int(lay['d2'])]))
    assert all(d in (6, 8) for d in degs) and int(lay['SC']) == 60 and int(lay['s']) == 184, lay
    pd = {}
    for d in degs:
        pd[d] = N1.pins_deg(rec, d)
        print('PINS d%d %s' % (d, pd[d]['chk']), flush=True)
    cls_list = a.cls or list(range(len(rec['results'])))
    tubes, notes = classify(rec, cls_list, TABLES[a.table]['keys'])
    d0, d1 = min(pd), max(pd)
    for t in tubes:
        t['grp'] = 0 if t['d'] == d0 else 1
    lys = {0: pd[d0]['ly'], 1: pd[d1]['ly']}
    keep = []
    for t in tubes:
        bad = [u['cls'] for u in keep if not N1.pair_ok(u, t, lys)]
        if bad:
            notes[t['cls']] = 'not separated from %s' % bad
            print('DROP %d: not separated from %s' % (t['cls'], bad), flush=True)
        else:
            keep.append(t)
    tubes = keep
    labels = [rec['results'][t['cls']].get('label', t['cls']) for t in tubes]
    drops = [x.get('label', i) for i, x in enumerate(rec['results']) if i not in {t['cls'] for t in tubes}]
    assert len(set(labels)) == len(labels) and len(tubes) + len(drops) == 120, (len(tubes), len(drops))
    ok = all(p['ok'] for p in pd.values()) and not eb
    print('BOX tubes %d (u %d, hand %d, charts %s) drops %d pairs %d levels %s pins_ok %s' % (
        len(tubes), sum(t['kill'] == 'u' for t in tubes), sum(t['kill'] == 'hand' for t in tubes),
        sorted(set(t['key'] for t in tubes)), len(drops), len(tubes) * (len(tubes) - 1) // 2,
        sorted(set(t['level'] for t in tubes)), ok), flush=True)
    print('NOTES %s' % json.dumps({str(k): v for k, v in sorted(notes.items())}), flush=True)
    out = dict(gen=SELF, rec=a.rec, table=a.table,
               tubes=[dict(cls=t['cls'], d=t['d'], key=t['key'], kill=t['kill'], kd=t['kd'], level=t['level'],
                           reg=t['reg']) for t in tubes], drops=drops, notes=notes,
               pins={d: p['chk'] for d, p in pd.items()}, ok=ok, files=[])
    if a.cmd == 'emit':
        assert ok, 'pin checks failed: nothing emitted'
        tag, outdir = a.tag, a.outdir
        files = []
        for d in degs:
            if not os.path.exists(os.path.join(outdir, 'PTMF3Leaf_Pack%d_v2.lean' % d)):
                files.append(V2.pack_module(d, pd[d]['ly'], outdir))
            if not os.path.exists(os.path.join(outdir, 'PTMF3Leaf_%s_pins%d_v2.lean' % (tag, d))):
                files.append(V2.pins_module(tag, d, pd[d]['ly'], pd[d]['pins'], rec, src, outdir))
        for k in sorted(set(t['key'] for t in tubes)):
            assert os.path.exists(os.path.join(outdir, 'PTMF3Leaf_Chart%s_v1.lean' % k)), 'chart module %s missing' % k
        batches = []
        for d in degs:
            td = [t for t in tubes if t['d'] == d]
            for k in range(0, len(td), a.batch):
                nm, L = lean_batch(tag, d, pd[d]['ly'], td[k:k + a.batch], k // a.batch, src)
                path = os.path.join(outdir, nm + '.lean')
                if a.reuse_leaves and os.path.exists(path):
                    print('REUSE %s' % path, flush=True)
                else:
                    files.append(N1.write_new(path, L))
                batches.append(nm)
        L = lean_box(tag, rec, pd, tubes, drops, batches, src, a.table)
        files.append(N1.write_new(os.path.join(outdir, 'PTMNPBox_%s_v2.lean' % tag), L))
        for f in files:
            print('WROTE %s %d bytes sha16 %s' % (f['path'], f['bytes'], f['sha16']), flush=True)
        print('BUILD ORDER %s' % ' '.join(batches + ['PTMNPBox_%s_v2' % tag]), flush=True)
        out['files'] = files
    if a.json:
        with open(a.json, 'w') as f:
            json.dump(out, f, default=str, indent=1)
    return 0 if ok else 1

if __name__ == '__main__':
    sys.exit(main())
