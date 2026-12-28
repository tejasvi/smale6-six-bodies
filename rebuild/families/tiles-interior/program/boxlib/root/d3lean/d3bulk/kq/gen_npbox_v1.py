#!/usr/bin/env python3

import argparse
import hashlib
import json
import os
import sys

import numpy as np

sys.set_int_max_str_digits(0)
S = 'BOXLIB'
K = S + '/d3lean/d3bulk/kq'
for _p in (K, S + '/d3lean/ptm/kill', S + '/d3np_adisc'):
    if _p not in sys.path:
        sys.path.insert(0, _p)
import gen_f3_leaf_v1 as GF

PV, R, KL, E = GF.PV, GF.R, GF.KL, GF.E
P = PV.P
SELF = hashlib.sha256(open(os.path.abspath(__file__), 'rb').read()).hexdigest()[:16]
PBP = [('pv', 0), ('pv', 1), ('pv', 2), ('pv', 3), ('mul', 4, 1), ('add', 1, 4), ('rcp', 1, 0), ('mul', 5, 4),
       ('mul', 1, 2), ('neg', 1)]
NS_PINS = 'PTMF3Leaf.%s_d%d'
LAYQ = {6: 'PTMF3Leaf.LAY6', 8: 'PTMGb1.LAYg'}
DECQ = {6: 'PTMF3Leaf.decP6', 8: 'PTMGb1.decP'}
LAYOK = {6: 'PTMF3Leaf.LAY6_ok', 8: 'PTMGb1.LAYg_ok'}

def mono(ly, i, c):

    return (c * (1 << (ly.s * ly.idx(tuple(1 if j == i else 0 for j in range(ly.n))))), 0, abs(c), 0)

def pins_deg(rec, d):

    pins, bok = PV.setup_deg(rec, d)
    G = P.G
    ly = G['ly']
    b = rec['box']
    m1c, m2c, hq = int(b['m1q']), int(b['m2q']), int(b['hq'])
    acr, aci = int(rec['acq'][0]), int(rec['acq'][1])
    raq = int(round(rec['r'] * 2 ** 30))
    T0, T1, T2 = G['T']
    hd = hq / 2 ** 30
    m1v = m1c / 2 ** 30 + hd * T0
    m2v = m2c / 2 ** 30 + hd * T1
    av = complex(acr, aci) / 2 ** 30 + (raq / 2 ** 30) * T2
    seed, seedD = GF.PG.to_model(ly, P.taylor3(1 / (m1v * av + m2v), G['N'], d)[0])
    sb = R.cm_mk(ly, *seedD)
    res, okp = R.eval_prog(ly, PBP, [], pins[:4], [sb[0]])
    c30 = 1 << 30
    chk = dict(
        bok=bok, sbok=sb[1], pbev=okp, pb=(R.node_at(res, 9) == tuple(pins[4])),
        pm1=(tuple(pins[0]) == R.cm_add(R.cm_cst(ly, m1c * c30, 0), mono(ly, 0, hq * c30))),
        pm2=(tuple(pins[1]) == R.cm_add(R.cm_cst(ly, m2c * c30, 0), mono(ly, 1, hq * c30))),
        pm3=(tuple(pins[2]) == R.cm_add(R.cm_add(R.cm_cst(ly, (c30 - m1c - m2c) * c30, 0), mono(ly, 0, -hq * c30)),
                                        mono(ly, 1, -hq * c30))),
        pa=(tuple(pins[3]) == R.cm_add(R.cm_cst(ly, acr * c30, aci * c30), mono(ly, 2, raq * c30))))
    return dict(d=d, ly=ly, pins=pins, seedD=seedD, chk=chk, ok=all(chk.values()),
                box=dict(m1c=m1c, m2c=m2c, hq=hq, acr=acr, aci=aci, raq=raq))

def outer(ly, cenD, rad):

    out, ok = [], True
    for k in (0, 1):
        m, okm = R.cm_mk(ly, *cenD[k])
        cx, cy = KL.dig0(ly, m[0]), KL.dig0(ly, m[1])
        sm = R.cm_sub(m, R.cm_cst(ly, cx, cy))
        ok = ok and okm and sm[2] < ly.HALF
        out.append((k, cx, cy, KL.hiv(ly, sm) + rad[k]))
    return out, ok

def disc_sep(q, q2, neg):

    f = neg and q[0] >= 2
    ex = q[1] + q2[1] if f else q[1] - q2[1]
    ey = q[2] + q2[2] if f else q[2] - q2[2]
    return q[0] == q2[0] and (q[3] + q2[3]) ** 2 < ex * ex + ey * ey

def reg_sep(r1, r2, neg):
    return any(disc_sep(q, q2, neg) for q in r1 for q2 in r2)

def pair_ok(ti, tj, lys):

    if ti['grp'] == tj['grp']:
        ly = lys[ti['grp']]
        return any(KL.disj_pair(ly, ti['cenD'][k], tj['cenD'][k], ti['rad'][k], tj['rad'][k]) for k in (0, 1))
    return reg_sep(ti['reg'], tj['reg'], False) and reg_sep(ti['reg'], tj['reg'], True)

def classify(rec, cls_list):

    tubes, notes = [], {}
    end = set(rec.get('end') or []) & set(rec.get('nod2') or [])
    for ci in cls_list:
        x = rec['results'][ci]
        if not x.get('ok'):
            notes[ci] = 'tube failed in production'
            continue
        if x.get('chart'):
            notes[ci] = 'chart %s' % ''.join(x['chart'])
            continue
        if ci in end:
            notes[ci] = 'END (nod2)'
            continue
        try:
            L = GF.leaf_data(rec, ci)
        except AssertionError as e:
            notes[ci] = 'leaf_data: %s' % e
            continue
        tube_ok = L['ob_same'] and L['kr_dsl']['st'] == 'PASS' and L['kr_v2']['st'] == 'PASS'
        if not tube_ok:
            notes[ci] = 'tube re-check failed'
            continue
        ly = L['ly']
        nz = all(KL.lo_ok(ly, R.cm_mk(ly, *L['cenD'][k])[0], L['rad'][k] + 1) for k in (0, 1))
        if not nz:
            notes[ci] = 'nzOK fails'
            continue
        claimed = set((L['kill_rec'] or {}).get('passing') or [])
        kill_ok = (L['okp'] and claimed <= set(L['kill_for'].get('passing') or []) and L['kd'][0] in (1, 3, 4)
                   and L['kd'][0] in claimed and L['kill_lean_mirror'])
        reg, rok = outer(ly, L['cenD'], L['rad'])
        if not rok:
            notes[ci] = 'outer region guard fails'
            continue
        tubes.append(dict(cls=ci, label=x.get('label', ci), d=L['d'], L=L, cenD=L['cenD'], rad=L['rad'], reg=reg,
                          kill=('u' if kill_ok else 'hand'), kd=L['kd']))
        print('CLASS %d d%d kill %s: tube diffP-J %s m %+.3e B %.4f | kill passing record %s rerun %s, KData %s, mirror %s'
              % (ci, L['d'], 'u' if kill_ok else 'hand', L['kr_v2']['st'], L['kr_v2']['margin'], L['kr_v2']['maxBrow'],
                 sorted(claimed), (L['kill_for'] or {}).get('passing'), L['kd'], L['kill_lean_mirror']), flush=True)
    return tubes, notes

def lean_box(tag, rec, pd, tubes, drops, batches, src):

    b = pd[min(pd)]['box']
    d0 = min(pd)
    d1 = max(pd)
    imps = ['D3PTMNPBox_v1'] + ['PTMF3Leaf_%s_pins%d_v1' % (tag, d) for d in sorted(pd)] + batches
    L = ['\n'.join('import %s' % m for m in imps), '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '',
         '/-! NP box of F3 disc `%s` (`PTMNPBox_%s_v1.lean`, generated by gen_npbox_v1.py %s from %s): %d chart-H' % (
             tag, tag, SELF, src, len(tubes)),
         'tubes (layout groups d%d and d%d) and %d handed-off labels; `BOX_ok : D3PTM.NP.NPBoxOK BOX`. -/' % (
             d0, d1, len(drops)), '', 'namespace PTMNPBox.%s' % tag, '', 'noncomputable section', '']

    def cl(d, P_):
        ly = pd[d]['ly']
        return GF.cl_fn(ly, [ly.s * ly.idx(a) for a in ly.K])(P_)

    tl = []
    for t in tubes:
        g = 0 if t['d'] == d0 else 1
        ns = 'PTMNPLeaf.%s_d%d' % (tag, t['d'])
        kv = ('D3PTM.NP.KEvF.u ⟨%d, %s, %s, %s⟩' % tuple([t['kd'][0]] + [E.nat(v) for v in t['kd'][1:]])
              if t['kill'] == 'u' else 'D3PTM.NP.KEvF.hand')
        seed = '%s.C%d_seed' % (ns, t['cls']) if t['kill'] == 'u' else '[]'
        tl.append('⟨%d, PTM.T4.P0, %s.C%d_cen, %s.C%d_rad, %s.C%d_Y, %s, %s⟩' % (
            g, ns, t['cls'], ns, t['cls'], ns, t['cls'], seed, kv))
    L.append('def BOXT : List D3PTM.NP.TubeF := [%s]' % ', '.join(tl))
    L.append('')
    L.append('def BOXR : List (List D3PTM.Gb1.Disc) := [%s]' % ', '.join(
        '[%s]' % ', '.join('(%d, %d, %d, %d)' % q for q in t['reg']) for t in tubes))
    L.append('')
    sbs = {}
    for d in sorted(pd):
        sr, si = pd[d]['seedD']
        sbs[d] = '[%s (%s, %s)]' % (DECQ[d], cl(d, sr), cl(d, si))
    pn = {d: '[%s]' % ', '.join('%s.%s' % (NS_PINS % (tag, d), n) for n in ('PM1', 'PM2', 'PM3', 'PA', 'PB'))
          for d in pd}
    L += ['def BOX : D3PTM.NP.NPBox where', '  ly0 := %s' % LAYQ[d0], '  ly1 := %s' % LAYQ[d1],
          '  m1c := %d' % b['m1c'], '  m2c := %d' % b['m2c'],
          '  hq := %d' % b['hq'], '  acr := %d' % b['acr'], '  aci := %d' % b['aci'], '  raq := %d' % b['raq'],
          '  P0 := %s' % pn[d0], '  P1 := %s' % pn[d1], '  sb0 := %s' % sbs[d0], '  sb1 := %s' % sbs[d1],
          '  tubes := BOXT', '  oreg := BOXR', '  drops := [%s]' % ', '.join(str(v) for v in drops), '']
    for g in (0, 1):
        L += ['theorem BOX_pins%d : D3PTM.NP.PinsOK BOX %d where' % (g, g)]
        L += ['  %s := by decide +kernel' % f for f in ('len', 'pm1', 'pm2', 'pm3', 'pa', 'sbok', 'pbev', 'pb')]
        L.append('')
    n = len(tubes)

    def kterm(t):
        if t['kill'] == 'u':
            return 'D3PTM.NP.killOKF_u rfl PTMNPLeaf.%s_d%d.C%d_kill (by decide)' % (tag, t['d'], t['cls'])
        return 'D3PTM.NP.killOKF_hand rfl'

    def cases(field, names):
        if n == 0:
            return ['  %s := by' % field, '    intro i hi', '    exact absurd hi (Nat.not_lt_zero i)']
        return ['  %s := by' % field, '    intro i hi', '    have hn : BOX.tubes.length = %d := rfl' % n,
                '    rw [hn] at hi', '    interval_cases i', '    exacts [%s]' % ', '.join(names)]

    L += ['theorem BOX_ok : D3PTM.NP.NPBoxOK BOX where',
          '  DF0 := PTM.digitFacts_of_layOK %s %s (by decide +kernel) (by decide +kernel)' % (LAYQ[d0], LAYOK[d0]),
          '  DF1 := PTM.digitFacts_of_layOK %s %s (by decide +kernel) (by decide +kernel)' % (LAYQ[d1], LAYOK[d1]),
          '  sc0 := rfl', '  sc1 := rfl', '  hq_pos := by decide', '  raq_pos := by decide',
          '  pins0 := BOX_pins0', '  pins1 := BOX_pins1', '  grp := by decide +kernel', '  clen := by decide +kernel']
    L += cases('tube', ['PTMNPLeaf.%s_d%d.C%d_tubeT' % (tag, t['d'], t['cls']) for t in tubes])
    L += ['  nz := by decide +kernel']
    L += cases('kill', [kterm(t) for t in tubes])
    L += ['  reg := by decide +kernel', '  sep := by decide +kernel', '  count := by decide +kernel', '',
          'end', '', 'end PTMNPBox.%s' % tag, '', '#print axioms PTMNPBox.%s.BOX_ok' % tag, '']
    return L

def lean_batch(tag, d, ly, pins_ns, tubes, idx, src):

    lay, dp = GF.LAYS[d]['lay'], GF.LAYS[d]['decP']
    cl = GF.cl_fn(ly, [ly.s * ly.idx(a) for a in ly.K])
    ns = 'PTMNPLeaf.%s_d%d' % (tag, d)
    nm = 'PTMNPLeaf_%s_d%d_b%d_v1' % (tag, d, idx)
    imps = ['PTMF3Leaf_%s_pins%d_v1' % (tag, d), 'PTMF3Leaf_ChartH_v1', 'PTMKillCx_v1']
    L = ['\n'.join('import %s' % m for m in imps), '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '',
         '/-! F3 class leaves of disc `%s` at degree %d, batch %d (`%s.lean`, generated by gen_npbox_v1.py %s from %s):' % (
             tag, d, idx, nm, SELF, src),
         'classes %s. Tube leaves in the forms of gen_f3_leaf_v1 (`C<i>_ok`, `C<i>_tubeT`), kill leaves `C<i>_kill`. -/' % (
             ', '.join(str(t['cls']) for t in tubes)), '', 'namespace %s' % ns, '',
         'open PTMGb1 PTMF3Leaf %s' % pins_ns, '', 'noncomputable section', '']
    for t in tubes:
        Ld, c = t['L'], 'C%d' % t['cls']
        L += ['def %s_cenK : List (List Int × List Int) := [%s]' % (c, ', '.join(
                  '(%s, %s)' % (cl(a), cl(b)) for a, b in Ld['cenD'])),
              'def %s_cen : List (Int × Int) := %s_cenK.map %s' % (c, c, dp),
              'def %s_rad : List Nat := [%s]' % (c, ', '.join(E.nat(r) for r in Ld['rad'])),
              'def %s_YK : List (List (List Int × List Int)) := [%s]' % (c, ', '.join(
                  '[' + ', '.join('(%s, %s)' % (cl(m[0]), cl(m[1])) for m in row) + ']' for row in Ld['Ym'])),
              'def %s_Y : List (List (Int × Int)) := %s_YK.map (List.map %s)' % (c, c, dp), '',
              'theorem %s_ok : PTM.tubeCheck %s FP_H FO_H JP_H JO_H %s_cen %s_rad %s_Y %s [] = true := by' % (
                  c, lay, c, c, c, GF.PL),
              '  decide +kernel', '',
              'theorem %s_tubeT : PTM.tubeCheck %s FP_H FO_H (PTM.diffP (Int.ofNat %s.ONE) %s_cen.length FP_H).1' % (
                  c, lay, lay, c),
              '    (PTM.jacOut (PTM.diffP (Int.ofNat %s.ONE) %s_cen.length FP_H).2 FO_H %s_cen.length) %s_cen %s_rad %s_Y' % (
                  lay, c, c, c, c, c),
              '    %s [] = true := by' % GF.PL,
              '  have e1 : %s_cen.length = 5 := by decide +kernel' % c,
              '  have e2 : Int.ofNat %s.ONE = Int.ofNat (nat_lit %d) := rfl' % (lay, GF.ONE60),
              '  rw [e1, e2, JP_H_eq, JO_H_eq]', '  exact %s_ok' % c, '']
        if t['kill'] == 'u':
            tt, lM5, lL0, lNum = Ld['kd']
            L += ['def %s_seedK : List (List Int × List Int) := [%s]' % (c, ', '.join(
                      '(%s, %s)' % (cl(a), cl(b)) for a, b in Ld['seedD'])),
                  'def %s_seed : List (Int × Int) := %s_seedK.map %s' % (c, c, dp), '',
                  'theorem %s_kill : PTM.killCheckC %s DU KP_H KO_H %s_cen %s_rad %s %s_seed KQS_H ⟨%d, %s, %s, %s⟩ = true := by' % (
                      c, lay, c, c, GF.PL, c, tt, E.nat(lM5), E.nat(lL0), E.nat(lNum)),
                  '  decide +kernel', '']
    L += ['end', '', 'end %s' % ns, '']
    L += ['#print axioms %s.C%d_tubeT' % (ns, t['cls']) for t in tubes]
    L += ['#print axioms %s.C%d_kill' % (ns, t['cls']) for t in tubes if t['kill'] == 'u']
    L.append('')
    return nm, L

def write_new(path, lines):
    assert not os.path.exists(path), 'refusing to overwrite %s' % path
    txt = '\n'.join(lines)
    with open(path, 'w') as f:
        f.write(txt)
    return dict(path=path, bytes=len(txt.encode()), sha16=hashlib.sha256(txt.encode()).hexdigest()[:16])

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cmd', choices=['check', 'emit'])
    ap.add_argument('rec')
    ap.add_argument('tag', nargs='?')
    ap.add_argument('outdir', nargs='?')
    ap.add_argument('--cls', type=int, action='append', default=[])
    ap.add_argument('--batch', type=int, default=8)
    ap.add_argument('--reuse-leaves', action='store_true', help='keep existing leaf batch modules of the same name')
    ap.add_argument('--json', default='')
    a = ap.parse_args()
    eb = PV.engine_check()
    print('gen_npbox_v1 sha16 %s | gen_f3_leaf_v1 sha16 %s | engine pins %s' % (
        SELF, GF.SELF, 'OK' if not eb else 'MISMATCH %s' % eb), flush=True)
    rec = PV.load(a.rec)
    src = os.path.relpath(a.rec, S)
    lay = rec['layout']
    degs = sorted(dict.fromkeys([int(lay['d1']), int(lay['d2'])]))
    assert all(d in (6, 8) for d in degs) and int(lay['SC']) == 60 and int(lay['s']) == 184, lay
    pd = {}
    for d in degs:
        pd[d] = pins_deg(rec, d)
        print('PINS d%d %s' % (d, pd[d]['chk']), flush=True)
    cls_list = a.cls or list(range(len(rec['results'])))
    tubes, notes = classify(rec, cls_list)
    d0, d1 = min(pd), max(pd)
    for t in tubes:
        t['grp'] = 0 if t['d'] == d0 else 1
    lys = {0: pd[d0]['ly'], 1: pd[d1]['ly']}

    keep = []
    for t in tubes:
        bad = [u['cls'] for u in keep if not pair_ok(u, t, lys)]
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
    npairs = len(tubes) * (len(tubes) - 1) // 2
    print('BOX tubes %d (u %d, hand %d) drops %d pairs %d pins_ok %s' % (
        len(tubes), sum(t['kill'] == 'u' for t in tubes), sum(t['kill'] == 'hand' for t in tubes), len(drops), npairs,
        ok), flush=True)
    print('NOTES %s' % json.dumps({str(k): v for k, v in sorted(notes.items())}), flush=True)
    out = dict(gen=SELF, rec=a.rec, tubes=[dict(cls=t['cls'], d=t['d'], kill=t['kill'], kd=t['kd'], reg=t['reg'])
                                           for t in tubes], drops=drops, notes=notes, pins={d: p['chk'] for d, p in pd.items()},
               ok=ok, files=[])
    if a.cmd == 'emit':
        assert ok, 'pin checks failed: nothing emitted'
        tag, outdir = a.tag, a.outdir
        files = []
        for d in degs:
            if not os.path.exists(os.path.join(outdir, 'PTMF3Leaf_%s_pins%d_v1.lean' % (tag, d))):
                files.append(GF.pins_module(tag, d, pd[d]['ly'], pd[d]['pins'], rec, src, outdir))
        batches = []
        for d in degs:
            td = [t for t in tubes if t['d'] == d]
            for k in range(0, len(td), a.batch):
                nm, L = lean_batch(tag, d, pd[d]['ly'], NS_PINS % (tag, d), td[k:k + a.batch], k // a.batch, src)
                path = os.path.join(outdir, nm + '.lean')
                if a.reuse_leaves and os.path.exists(path):
                    print('REUSE %s' % path, flush=True)
                else:
                    files.append(write_new(path, L))
                batches.append(nm)
        L = lean_box(tag, rec, pd, tubes, drops, batches, src)
        files.append(write_new(os.path.join(outdir, 'PTMNPBox_%s_v1.lean' % tag), L))
        for f in files:
            print('WROTE %s %d bytes sha16 %s' % (f['path'], f['bytes'], f['sha16']), flush=True)
        print('BUILD ORDER %s' % ' '.join(batches + ['PTMNPBox_%s_v1' % tag]), flush=True)
        out['files'] = files
    if a.json:
        with open(a.json, 'w') as f:
            json.dump(out, f, default=str, indent=1)
    return 0 if ok else 1

if __name__ == '__main__':
    sys.exit(main())
