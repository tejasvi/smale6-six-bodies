#!/usr/bin/env python3

import json
import os
import re
import sys
from fractions import Fraction

LY = 'NECK1.LAY_n3d9sc96s256'

CH = {
    'O': dict(kind='CHTail.LN.lnOKind', ok='CHTail.LN.lnOKind_okLU', hex='NECK1.HexTLN.hTex_O', fpm='NECK1.P1.Kinds9V1',
              fk='FO', m=6, K0=6, Kf0=15, sem='NECK1H.KillSemOV2', R='U3', glue='NECK1H.GlueO5V1', ko=26),
    'Oa': dict(kind='CHTail.LN.lnOaKind', ok='CHTail.LN.lnOaKind_okLU', hex='NECK1.HexTLN.hTex_Oa', fpm='NECK1.P1.Kinds9V1',
               fk='FOa', m=6, K0=6, Kf0=15, sem='NECK1H.KillSemOaV2', R='U3', glue='NECK1H.GlueOa5V1', ko=28),
    'S': dict(kind='CHTail.LN.lnSKind', ok='CHTail.LN.lnSKind_okLU', hex='NECK1.HexTLN.hTex_S', fpm='NECK1.P1.Kinds9V2',
              fk='FS', m=6, K0=6, Kf0=15, sem='NECK1H.KillSemSV2', R='U3', glue='NECK1H.GlueS5K', ko=25),
    'HR': dict(kind='CHTail.LN.lnHRKind', ok='CHTail.LN.lnHRKind_okLU', hex='NECK1.HexTLN.hTex_HR', fpm='NECK1.P1.Kinds9V2',
               fk='FHR', m=5, K0=5, Kf0=14, sem='NECK1H.KillSemHRV1', R='HR', glue='NECK1H.GlueHR5', ko=23),
    'OaNp': dict(kind='CHTail.LN.lnOaNpKind', ok='CHTail.LN.lnOaNpKind_okLU', hex='NECK1.HexTLN.hTex_OaNp',
                 fpm='NECK1.P1.Kinds9V2', fk='FOaNp', m=5, K0=6, Kf0=15, sem='NECK1H.KillSemOaNpV1', R='U3',
                 glue='NECK1H.GlueOaN5', ko=24),
    'OaNm': dict(kind='CHTail.LN.lnOaNmKind', ok='CHTail.LN.lnOaNmKind_okLU', hex='NECK1.HexTLN.hTex_OaNm',
                 fpm='NECK1.P1.Kinds9V2', fk='FOaNm', m=5, K0=6, Kf0=15, sem='NECK1H.KillSemOaNmV1', R='U3',
                 glue='NECK1H.GlueOaN5', ko=24),
    'OH': dict(kind='NECK1H.KHE.lnOKindHE', ok='NECK1H.KHE.lnOKindHE_okLU', hex='NECK1.HexTLN.hTex_O', fpm='NECK1.P1.Kinds9V1',
               fk='FO', m=6, K0=6, Kf0=15, sem='NECK1H.KillSemOHV1', R='U3', glue='NECK1H.GlueOHV1', ko=30),
    'OaH': dict(kind='NECK1H.KHE.lnOaKindHE', ok='NECK1H.KHE.lnOaKindHE_okLU', hex='NECK1.HexTLN.hTex_Oa',
                fpm='NECK1.P1.Kinds9V1', fk='FOa', m=6, K0=6, Kf0=15, sem='NECK1H.KillSemOaHV1', R='U3',
                glue='NECK1H.GlueOaHV1', ko=32),
}
GLUE_MOD = {'O': 'NECK1H.GlueO5V1', 'Oa': 'NECK1H.GlueOa5V1', 'S': 'NECK1H.GlueS5KV1', 'HR': 'NECK1H.GlueHR5V1',
            'OaNp': 'NECK1H.GlueOaN5V1', 'OaNm': 'NECK1H.GlueOaN5V1', 'OH': 'NECK1H.GlueOHV1', 'OaH': 'NECK1H.GlueOaHV1'}

HIDX = {'OH': (26, 27, 28, 29), 'OaH': (28, 29, 30, 31)}

H_C = Fraction(1, 4) - Fraction(1, 1024)
H_SC = 2 ** 96

def _out(e):

    if isinstance(e, (list, tuple)):
        if e[0] != 'out':
            raise SystemExit('atom expression %r: only (.out k)' % (e,))
        return int(e[1])
    return int(e)

def parse_atoms(a):

    out = []
    if isinstance(a, list):
        for x in a:
            t = x[0]
            if t == 'ge':
                out.append(('ge', _out(x[1]), int(x[2])))
            elif t in ('imNe', 'reNeg'):
                out.append((t, _out(x[1]), None))
            elif t == 'ltQ':
                out.append(('ltQ', _out(x[1]), (_out(x[2]), int(x[3]), int(x[4]), int(x[5]))))
            else:
                raise SystemExit('unknown atom %r' % (x,))
        return out
    body = a.strip()
    if body.startswith('['):
        body = body[1:]
    if body.endswith(']'):
        body = body[:-1]
    for part in [p.strip() for p in body.split(',') if p.strip()]:
        m = re.fullmatch(r'\.ge\s*\(\.out\s+(\d+)\)\s+(\d+)', part)
        if m:
            out.append(('ge', int(m.group(1)), int(m.group(2))))
            continue
        m = re.fullmatch(r'\.(imNe|reNeg)\s*\(\.out\s+(\d+)\)', part)
        if m:
            out.append((m.group(1), int(m.group(2)), None))
            continue
        m = re.fullmatch(r'\.ltQ\s*\(\.out\s+(\d+)\)\s*\(\.out\s+(\d+)\)\s+(\d+)\s+(\d+)\s+(\d+)', part)
        if m:
            out.append(('ltQ', int(m.group(1)), (int(m.group(2)), int(m.group(3)), int(m.group(4)), int(m.group(5)))))
            continue
        raise SystemExit('cannot parse atom %r in %r' % (part, a))
    return out

def atom_lean(t, o, l):
    if t == 'ge':
        return '.ge (.out %d) %d' % (o, l)
    if t in ('imNe', 'reNeg'):
        return '.%s (.out %d)' % (t, o)
    if t == 'ltQ':
        b, qn, qd, ll = l
        return '.ltQ (.out %d) (.out %d) %d %d %d' % (o, b, qn, qd, ll)
    raise SystemExit('unknown atom kind %s' % t)

def atoms_lean(at):
    return '[' + ', '.join(atom_lean(t, o, l) for t, o, l in at) + ']'

def rfac(R, k):
    if R == 'HR':
        return '(((P 0 : ℂ) ^ 2)⁻¹ * ((pins.getD 3 0) ^ 2)⁻¹) ^ %d' % k
    return '((NECK1H.pmU3 P (pins.getD 3 0)) ^ 2)⁻¹ ^ %d' % k

def emit_rec(n, r, spec, L):
    c = CH[r['chart']]
    a = r['leaf']
    leaf = spec['leaves'][a]
    lm = leaf['module']
    at = parse_atoms(r['atoms'])
    pos = {}
    for idx, (t, o, l) in enumerate(at):
        pos[(t, o)] = (idx, l)
    i, j = r['i'], r['j']
    kt = kt_of(spec, lm)
    L.append('noncomputable abbrev KU_%d : Kind := %s.getD (%s.TS.getD %d default).kind default' % (n, kt, lm, j))
    L.append('noncomputable abbrev tU_%d : Tube := decTubeS %s (%s.TS.getD %d default)' % (n, LY, lm, j))
    L.append('noncomputable abbrev KF_%d : Kind := %s.getD (%s.TS.getD %d default).kind default' % (n, kt, lm, i))
    L.append('noncomputable abbrev tF_%d : Tube := decTubeS %s (%s.TS.getD %d default)' % (n, LY, lm, i))
    sig = '%s %s.CS %s.HS KU_%d tU_%d KF_%d tF_%d' % (LY, lm, lm, n, n, n, n)
    if leaf.get('facts'):
        L.append('theorem hD_%d : TubeFactsDC %s :=' % (n, sig))
        L.append('  %s.dep_facts hL (i := %d) (j := %d) (by decide) (by decide) rfl rfl (by decide) (by decide)' % (leaf['facts'], i, j))
    else:
        L.append('theorem hD_%d : TubeFactsDC %s :=' % (n, sig))
        L.append('  dep_rec_factsd hL %s.box_ok kinds_ok (all_len_%d) (i := %d) (j := %d) (by decide) (by decide) rfl rfl' % (lm, a, i, j))
        L.append('    (by decide) (by decide)')
    L.append('theorem hG2_%d : tU_%d.cen.length = 2 := by decide +kernel' % (n, n))
    L.append('theorem at_%d : tF_%d.atoms = %s := by decide +kernel' % (n, n, atoms_lean(at)))

    def mem(t, o):
        if (t, o) not in pos:
            raise SystemExit('record %d (%s): atom %s out %d missing in %s' % (n, r['chart'], t, o, r['atoms']))
        idx, l = pos[(t, o)]
        nm = 'a_%d_%s%d' % (n, {'imNe': 'm', 'ge': 'g', 'reNeg': 'r', 'ltQ': 'q'}[t], o)
        if nm not in done:
            if t in ('imNe', 'reNeg'):
                L.append('theorem %s : KA.%s (.out %d) ∈ tF_%d.atoms := by rw [at_%d]; decide' % (nm, t, o, n, n))
            elif t == 'ltQ':
                b, qn, qd, ll = l
                L.append('theorem %s : KA.ltQ (.out %d) (.out %d) %d %d %d ∈ tF_%d.atoms := by rw [at_%d]; decide'
                         % (nm, o, b, qn, qd, ll, n, n))
            else:
                L.append('theorem %s : KA.ge (.out %d) %d ∈ tF_%d.atoms := by rw [at_%d]; decide' % (nm, o, l, n, n))
            done.add(nm)
        return nm
    done = set()
    side = 'rfl rfl rfl rfl rfl hG2_%d hD_%d' % (n, n)
    pos_l = lambda o: '(by norm_num : 0 < %d)' % pos[('ge', o)][1]
    ch = r['chart']

    iMQ, iQ, iSG, iONE = HIDX.get(ch, (None, None, None, None))
    if iQ is not None and ('ltQ', iQ) in pos:
        route = 'H'
    elif iQ is not None and ('imNe', iQ) in pos:
        route = 'Eim'
    elif iQ is not None and ('reNeg', iQ) in pos:
        route = 'Ere'
    else:
        route = 'T2' if ('imNe', 0) in pos else 'K'
    if route in ('H', 'Eim', 'Ere'):
        aA, aMQ = mem('ge', 1), mem('ge', iMQ)
        if route == 'H':
            b, qn, qd, ll = pos[('ltQ', iQ)][1]
            if b != iONE:
                raise SystemExit('record %d: ltQ (.out %d) must compare with ONE (.out %d), got %d' % (n, iQ, iONE, b))
            lM = pos[('ge', 0)][1] if ('ge', 0) in pos else None
            if lM is None or ('reNeg', iSG) not in pos or qd <= 0:
                raise SystemExit('record %d: route H needs ge 0, reNeg %d, qd > 0: %s' % (n, iSG, at))
            mlo, qhi = Fraction(lM, H_SC), Fraction(qn, qd)
            if not ((9 * mlo + 1) * qhi <= H_C ** 3 + 27 * mlo * H_C ** 2 and qhi <= 3 * H_C ** 2):
                raise SystemExit('record %d: route H certificate FAILS (lM %d, qn %d, qd %d)' % (n, lM, qn, qd))
            aM, aQ, aS = mem('ge', 0), mem('ltQ', iQ), mem('reNeg', iSG)
        else:
            aQ = mem('imNe' if route == 'Eim' else 'reNeg', iQ)
    elif route == 'K':
        kk = [o for (t, o) in pos if t == 'ge' and c['K0'] <= o < c['Kf0']]
        if len(kk) != 1:
            raise SystemExit('record %d: K route needs one K output in [%d, %d): %s' % (n, c['K0'], c['Kf0'], at))
        k = kk[0] - c['K0']
        iK, iKf = c['K0'] + k, c['Kf0'] + k
        if ('ge', iKf) not in pos:
            raise SystemExit('record %d: Kf output %d missing' % (n, iKf))
        if k == 0:
            F = 'fun _ _ _ => 1'
            eK = 'fun P b fins pins h0 h1 h2 => by rw [%s.out_%d P b fins pins h0 h1 h2, mul_one]' % (c['sem'], iK)
            eKf = 'fun P b fins pins h0 h1 h2 => by rw [%s.out_%d P b fins pins h0 h1 h2, mul_one]' % (c['sem'], iKf)
        else:
            F = 'fun P _ pins => %s' % rfac(c['R'], k)
            eK = 'fun P b fins pins h0 h1 h2 => %s.out_%d P b fins pins h0 h1 h2' % (c['sem'], iK)
            eKf = 'fun P b fins pins h0 h1 h2 => %s.out_%d P b fins pins h0 h1 h2' % (c['sem'], iKf)
        aK, aKf = mem('ge', iK), mem('ge', iKf)
    else:
        aM, aA = mem('imNe', 0), mem('ge', 1)
    g = c['glue']
    if ch in ('O', 'Oa', 'OH', 'OaH'):
        nzx, nzy = (26, 27) if ch in ('Oa', 'OaH') else (4, 5)
        a2, a3, ax, ay = mem('ge', 2), mem('ge', 3), mem('ge', nzx), mem('ge', nzy)
        if route == 'H':
            kill = ('%s.hkill_H %s %s %s (by norm_num : 0 < %d) %s %s %s %s %s (by norm_num) (by norm_num) P z hz'
                    % (g, side, pos_l(1), pos_l(iMQ), qd, aA, aMQ, aM, aQ, aS))
        elif route in ('Eim', 'Ere'):
            kill = ('%s.hkill_E_%s %s %s %s %s %s %s P z hz'
                    % (g, 'im' if route == 'Eim' else 're', side, pos_l(1), pos_l(iMQ), aA, aMQ, aQ))
        elif route == 'K':
            kill = ('%s.hkill_K %s %s %s %s %s %s %s (by norm_num) (by norm_num) %s %s %s %s %s %s (F1 := %s) (F2 := %s) (%s) (%s) P z hz'
                    % (g, side, pos_l(iK), pos_l(iKf), pos_l(nzx), pos_l(nzy), pos_l(2), pos_l(3), aK, aKf, ax, ay, a2, a3,
                       F, F, eK, eKf))
        else:
            kill = '%s.hkill_T2 %s %s %s %s %s %s %s %s P z hz' % (g, side, pos_l(1), pos_l(2), pos_l(3), aM, aA, a2, a3)
        if ('ge', 24) in pos:
            dom = '%s.hdom %s %s %s %s %s %s %s P z hz' % (g, side, pos_l(2), pos_l(3), pos_l(24), a2, a3, mem('ge', 24))
        else:
            dom = '%s.hdom2 %s %s %s %s %s %s %s P z hz' % (g, side, pos_l(2), pos_l(3), pos_l(25), a2, a3, mem('ge', 25))
        tnz = '%s.htnz %s %s %s %s %s P u2 u3 X hz' % (g, side, pos_l(nzx), pos_l(nzy), ax, ay)
    elif ch == 'S':
        a2, a3, ax, ay = mem('ge', 2), mem('ge', 3), mem('ge', 4), mem('ge', 5)
        if route == 'K':
            kill = ('%s.hkill_K_kind %s %s %s %s %s %s %s (by norm_num) (by norm_num) %s %s %s %s %s %s (F1 := %s) (F2 := %s) (%s) (%s) P z (ne_of_gt hP.2.2) hz'
                    % (g, side, pos_l(iK), pos_l(iKf), pos_l(4), pos_l(5), pos_l(2), pos_l(3), aK, aKf, ax, ay, a2, a3, F, F, eK, eKf))
        else:
            kill = '%s.hkill_T2_kind %s %s %s %s %s %s %s %s P z (ne_of_gt hP.2.2) hz' % (g, side, pos_l(1), pos_l(2), pos_l(3), aM, aA, a2, a3)
        dom = '%s.hdom_kind %s %s %s %s %s %s %s P z hz' % (g, side, pos_l(2), pos_l(3), pos_l(24), a2, a3, mem('ge', 24))
        tnz = '%s.htnz %s %s %s %s %s P u2 u3 X hz' % (g, side, pos_l(4), pos_l(5), ax, ay)
    elif ch == 'HR':
        if route != 'K':
            raise SystemExit('record %d: HR has the K route only' % n)
        a0, a1, ae, aX, aY = mem('ge', 0), mem('ge', 1), mem('ge', 2), mem('ge', 3), mem('ge', 4)
        kill = ('%s.hkill_K_kind %s %s %s %s %s %s %s %s (by norm_num) (by norm_num) %s %s %s %s %s %s %s (F1 := %s) (F2 := %s) (%s) (%s) P z (ne_of_gt hP.2.2) hz'
                % (g, side, pos_l(iK), pos_l(iKf), pos_l(0), pos_l(1), pos_l(2), pos_l(3), pos_l(4), aK, aKf, a0, a1, ae, aX, aY,
                   F, F, eK, eKf))
        dom = '%s.hdom %s %s %s %s %s %s %s P z hz' % (g, side, pos_l(0), pos_l(1), pos_l(2), a0, a1, ae)
        tnz = '%s.htnz %s %s %s %s %s P u2 u3 X hz' % (g, side, pos_l(3), pos_l(4), aX, aY)
    else:
        tag = 'p' if ch == 'OaNp' else 'm'
        a2, a3, ax, ay = mem('ge', 2), mem('ge', 3), mem('ge', 4), mem('ge', 5)
        if route == 'K':
            kill = ('%s.hkill_%s_K_kind %s %s %s %s %s %s %s (by norm_num) (by norm_num) %s %s %s %s %s %s (F1 := %s) (F2 := %s) (%s) (%s) P z (ne_of_gt hP.2.2) hz'
                    % (g, tag, side, pos_l(iK), pos_l(iKf), pos_l(4), pos_l(5), pos_l(2), pos_l(3), aK, aKf, ax, ay, a2, a3,
                       F, F, eK, eKf))
        else:
            kill = '%s.hkill_%s_T2_kind %s %s %s %s %s %s %s %s P z (ne_of_gt hP.2.2) hz' % (g, tag, side, pos_l(1), pos_l(2), pos_l(3), aM, aA, a2, a3)
        dom = '%s.hdom_%s %s %s %s %s %s P z hz' % (g, tag, side, pos_l(2), pos_l(3), a2, a3)
        tnz = '%s.htnz_%s %s %s %s %s %s %s %s P u2 u3 X (ne_of_gt hP.2.2) hz' % (g, tag, side, pos_l(4), pos_l(5), pos_l(3), ax, ay, a3)
    hex_ = ('%s rfl rfl rfl rfl hG2_%d rfl rfl rfl hD_%d P (NECK1H.Cell.inBox_mono cont_%d hP.1)' % (c['hex'], n, n, a))
    L.append('noncomputable def rec_%d : NECK1H.Cell.CellRec2 %s inBase where' % (n, LY))
    L.append('  kind := %s' % c['kind'])
    L.append('  okLU := fun _ => %s' % c['ok'])
    L.append('  CS := %s.CS' % lm)
    L.append('  HS := %s.HS' % lm)
    L.append('  KU := KU_%d' % n)
    L.append('  tU := tU_%d' % n)
    L.append('  KF := KF_%d' % n)
    L.append('  tF := tF_%d' % n)
    L.append('  hn := rfl')
    L.append('  huOf := fun _ _ => rfl')
    L.append('  hTex := fun P hP => %s' % hex_)
    L.append('  hTnz := fun P hP u2 u3 X hz => %s' % tnz)
    L.append('  hkill := fun P hP z hz => %s' % kill)
    L.append('  hdom := fun P hP z hz => %s' % dom)
    L.append('')
    return route

def parse_kinds(kinds):

    if ':' not in kinds:
        return kinds, None
    m = {}
    for part in kinds.split(','):
        k, v = part.split(':')
        m[k.strip()] = v.strip()
    return None, m

def kt_of(spec, lm):
    if not spec.get('kmap'):
        return 'KT'
    full = sorted((k for k in spec['kmap'] if '.' in k and lm.startswith(k)), key=len, reverse=True)
    if full:
        return spec['kmap'][full[0]] + '.KT'
    pre = re.match(r'[A-Za-z]+', lm.split('.')[-1]).group(0)
    if pre not in spec['kmap']:
        raise SystemExit('leaf %s: no kinds module for prefix %s in %s' % (lm, pre, spec['kmap']))
    return spec['kmap'][pre] + '.KT'

def parse_cells(path):
    cells, order, cur = {}, [], None
    for line in open(path):
        line = line.rstrip('\n')
        if line.startswith('CELL '):
            f = line.split()
            cur = f[1]
            if cur in cells:
                raise SystemExit('duplicate cell %s' % cur)
            cells[cur] = {'cs': [int(v) for v in f[3].split(',')], 'hs': [int(v) for v in f[5].split(',')],
                          'count': int(f[7]), 'rows': []}
            order.append(cur)
            continue
        if cur is not None and line:
            cells[cur]['rows'].append(line.split('\t'))
    return cells, order

def spec_of_blk(cid, blk, tag, kinds):
    leaves, lidx, recs = [], {}, []
    for row in blk['rows']:
        mod, fns, i, j, ch, cls, path_, lcs, lhs, atoms = row[:10]
        if mod not in lidx:
            lidx[mod] = len(leaves)
            leaves.append({'module': mod, 'facts': fns})
        recs.append({'leaf': lidx[mod], 'i': int(i), 'j': int(j), 'chart': ch, 'atoms': atoms, 'class': cls, 'path': path_})
    if len(recs) != blk['count']:
        raise SystemExit('cell %s: %d rows, header COUNT %d' % (cid, len(recs), blk['count']))
    kopen, kmap = parse_kinds(kinds)
    return {'module': 'NECK1.CellR.%s%sR' % (tag, cid), 'kinds': kopen, 'kmap': kmap, 'cs': blk['cs'], 'hs': blk['hs'],
            'imports': [], 'leaves': leaves, 'recs': recs, 'count': blk['count']}

def emit_module(spec, root):
    mod = spec['module']
    charts = sorted({r['chart'] for r in spec['recs']})
    imps = ['NECK1H.CellKitV3', 'NECK1.HexTLNV1', 'PTMCore1.CompactV3'] + sorted({GLUE_MOD[ch] for ch in charts})
    for lf in spec['leaves']:
        imps.append(lf['module'])
        if lf.get('facts'):
            imps.append(lf.get('facts_module') or (lf['module'] + 'Facts'))
    imps += spec.get('imports', [])
    L = ['import %s' % m for m in dict.fromkeys(imps)]
    L += ['', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 4000000', '',
          '/-! # %s (neckLean1; generated by gen/ncell_v6.py = bigR1h1 neck1h_cell_v5 + full-prefix kinds): lower-neck cell records (CellRec2), %d records -/' % (mod, len(spec['recs'])),
          '', 'namespace %s' % mod, '', ('open PTM PTMCore1 %s' % spec['kinds']) if spec.get('kinds') else 'open PTM PTMCore1', '',
          'theorem hL : LayOK %s := ⟨%s_ok, by decide, by decide⟩' % (LY, LY), '',
          'noncomputable abbrev CSc : List ℤ := %s' % ('[' + ', '.join('(%d : ℤ)' % v for v in spec['cs']) + ']'),
          'noncomputable abbrev HSc : List ℕ := %s' % ('[' + ', '.join('(%d : ℕ)' % v for v in spec['hs']) + ']'),
          'def inBase (P : ℕ → ℝ) : Prop := NECK1H.Cell.cellBase CSc HSc P', '']
    need_local = any(not lf.get('facts') for lf in spec['leaves'])
    if need_local:
        if spec.get('kmap'):
            raise SystemExit('%s: leaves without facts modules need the single-kinds mode' % mod)
        L.append('theorem kinds_ok : KindsOK %s KT := kindsOK_of_b KT_ok' % LY)
    for a, lf in enumerate(spec['leaves']):
        lm = lf['module']
        L.append('theorem cont_%d : NECK1H.Cell.boxInB CSc HSc %s.CS %s.HS = true := by decide' % (a, lm, lm))
        if not lf.get('facts'):
            L.append('theorem all_len_%d : chunkBDd (decTubeS %s) %s KT (pins %s %s.CS %s.HS) %s.TS %s.PAR 0 %s.TS.length = true := by'
                     % (a, LY, LY, LY, lm, lm, lm, lm, lm))
            L.append('  rw [%s.len_ok]' % lm)
            L.append('  exact %s.all_ok' % lm)
    L.append('')
    routes = []
    for n, r in enumerate(spec['recs']):
        routes.append(emit_rec(n, r, spec, L))
    L.append('noncomputable def recs : List (NECK1H.Cell.CellRec2 %s inBase) := [%s]' % (LY,
             ', '.join('rec_%d' % n for n in range(len(spec['recs'])))))
    L.append('theorem hlen : recs.length = %d := rfl' % len(spec['recs']))
    L += ['', 'end %s' % mod, '']
    for n in range(len(spec['recs'])):
        L.append('#print axioms %s.rec_%d' % (mod, n))
    path = os.path.join(root, *mod.split('.')) + '.lean'
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w') as f:
        f.write('\n'.join(L) + '\n')
    print('WROTE %s: %d records (%s), routes %s' % (path, len(spec['recs']), ','.join(charts),
                                                    {x: routes.count(x) for x in sorted(set(routes))}))

def main():

    if sys.argv[1].endswith('.tsv'):
        path, ids, tag, root = sys.argv[1:5]
        kinds = sys.argv[5] if len(sys.argv) > 5 else 'NECK1.P1.Kinds9V5'
        cells, order = parse_cells(path)
        if ids == 'ALL':
            want = order
        elif ids.startswith('@'):
            want = [ln.strip() for ln in open(ids[1:]) if ln.strip()]
        else:
            want = ids.split(',')
        for cid in want:
            if cid not in cells:
                raise SystemExit('cell %s not found' % cid)
            emit_module(spec_of_blk(cid, cells[cid], tag, kinds), root)
        print('DONE %d cells' % len(want))
    else:
        spec = json.load(open(sys.argv[1]))
        kopen, kmap = parse_kinds(spec.get('kinds') or 'NECK1.P1.Kinds9V5')
        spec['kinds'], spec['kmap'] = kopen, kmap
        emit_module(spec, sys.argv[2])

if __name__ == '__main__':
    main()
