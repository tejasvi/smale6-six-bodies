import sys, os, time; sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0); sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
import numpy as np
import ea_cebs_v3 as X3, ea_ceb_v1 as C, ea_coll_v1 as EC, ea_piece_v1 as P, ea_oth_v1 as OTH, ea_ref_v1 as RF, ea_emit_v1 as EM
from ea_side_v1 import ONE, digs, z
HDR = X3.HDR; TMP = os.environ['EMTMP']; os.path.isdir(TMP) or TMP
def wdeg(T, box):

    S = P.sub(T, box) if list(box) != list(T.box) else T; w = np.zeros(3)
    for l in range(6):
        cr, ci = (digs(v, len(T.TS)) for v in S.cen[l][0]); m0 = max(1., abs(complex(cr[0], ci[0])))
        for m, a, b in zip(T.TS, cr, ci):
            d = sum(m)
            if d >= 4: w += np.array(m) * ((float(abs(a)) + float(abs(b))) / m0)
    return list(w)
TM = int(os.environ.get('TREEMAX', '6'))
class Many(Exception): pass
def cover(T0, sides, maxl, st):

    def go(box, sd):
        st['nodes'] += 1; st['at'] = ' '.join('%.6f+-%.6f' % (box[2 * i] / ONE, box[2 * i + 1] / ONE) for i in range(3)); res = {}
        if T0.kit == 'K8':
            Pc = T0 if list(box) == list(T0.box) else P.sub(T0, box)
            for s in sd:
                d = X3.phase(Pc, s)
                if d is not None: st['pcs'].append((Pc, d, s)); res[s] = ('pz', len(st['pcs']) - 1)
        rest = [s for s in sd if s not in res]
        if not rest: return res
        R, why = RF.make(T0, box); st['made'] += 1
        if R is not None:
            pcs, s3 = [], dict(tests=0, cone={}, bad={}, why='', at=''); ok = {}
            for s in rest:
                n0 = len(pcs)
                try: ok[s] = X3.tree(R, s, pcs, TM + n0, s3)
                except X3.Stop: del pcs[n0:]; s3['cone'] = {k: v for k, v in s3['cone'].items() if v < n0}
            why = s3['why'] or why
            if ok:
                st['refs'].append((R, pcs, s3)); k = len(st['refs']) - 1
                for s, t in ok.items(): res[s] = ('ref', k, t)
            rest = [s for s in rest if s not in ok]
            if not rest: return res
        st['why'] = why or '?'
        if len(st['pcs']) + len(st['refs']) >= maxl or st['made'] > 2 * maxl or min(box[2 * i + 1] / T0.box[2 * i + 1] for i in (0, 1)) < 2 ** -6: raise Many('%s at %s' % (st['why'], st['at']))
        w = (RF.axis(T0, box) or wdeg(T0, box)) if R is None else (OTH.weights(R) if st['why'].startswith('OTHER') else X3.weights(R, st['why'])); ax = max(range(3), key=lambda i: w[i] if box[2 * i + 1] % 2 == 0 else -1e12); c, h = box[2 * ax], box[2 * ax + 1]; r = h // 2; o = []
        for sg in (-1, 1): b = list(box); b[2 * ax], b[2 * ax + 1] = c + sg * r, r; o.append((c + sg * r, r, go(b, rest)))
        for s in rest: res[s] = ('uCt'[ax], (o[0][0], r), (o[1][0], r), o[0][2][s], o[1][2][s])
        return res
    return go(list(T0.box), list(sides))
def tube_text(TT, td, coll, ns, maxp=24, sides=(0, 1), force=False):
    t = time.process_time(); wide = max(TT.rad) / ONE >= 1e-7 or TT.kit != 'K8'
    if not wide or force:
        i, L = X3.tube_text(TT, td, coll, ns, maxp, sides)
        if (i['closed'] and len(i['closed']) == len(sides)) or max(TT.rad) / ONE < 1e-9: i['refs'] = 0; return i, [], [], L
        w3 = 'v3 ' + str(next(iter(i['why'].values()), ''))[:70] + ' | '
    else: w3 = ''
    T = TT if TT.kit == 'K8' else None; out = {}; whyd = {}; ST = {}
    st = dict(nodes=0, made=0, pcs=[], refs=[], why='', at='')
    try: out = cover(TT, sides, maxp, st)
    except Many as e:
        for s in sides:
            s1 = dict(nodes=0, made=0, pcs=[], refs=[], why='', at='')
            if len(sides) == 1: whyd[s] = str(e); break
            try: ST[s] = (cover(TT, [s], maxp, s1), s1)
            except Many as e1: whyd[s] = str(e1)
    if ST:
        st = dict(nodes=0, made=0, pcs=[], refs=[], why='', at='')
        for s, (o, s1) in ST.items():
            a, b = len(st['pcs']), len(st['refs']); mv = lambda q: ('pz', q[1] + a) if q[0] == 'pz' else ('ref', q[1] + b, q[2]) if q[0] == 'ref' else (q[0], q[1], q[2], mv(q[3]), mv(q[4])); st['pcs'] += s1['pcs']; st['refs'] += s1['refs']; out[s] = mv(o[s])
    closed = [s for s in sides if s in out]; info = dict(tube=TT.name, cls=TT.cls, tests=st['nodes'], pieces=len(st['pcs']) + sum(len(r[1]) for r in st['refs']), refs=len(st['refs']), secs=time.process_time() - t, cones=sum(1 for r in st['refs'] for _, d, _ in r[1] if d['kind'] == 'C'), closed=closed, why={s: w3 + str(whyd.get(s)) for s in sides if s not in out}, win=min([d['win'] for r in st['refs'] for _, d, _ in r[1] if d['kind'] == 'C'] or [0]), oth='finer')
    if not closed: return info, [], [], None
    cl = TT.cls; F = 'D.K D.wd D.ts6 D.tsY D.c0 D.h0 D.c1 D.h1 D.c2 D.h2 D.cenSt D.radN'; FZ = F + ' D.body D.outB'; bx = lambda b: ' '.join('(%d)' % v for v in b); imps, PRE, base = [], [], ns.split('.')[-1]
    L = ['/-! tube %s, class %s, sides %s: %d pieces, %d finer tubes -/' % (TT.name, cl, ' '.join('AB'[s] for s in closed), info['pieces'], info['refs']), 'namespace %s' % ns, '', 'open CB2 CB2M CB2O MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.KG MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2', '', 'noncomputable section', '', '/-- the census record of the tube -/', 'abbrev D : EKSL.L.TubeD := %s' % td, '',
         'theorem tg : tsGood D.K %d D.ts6 = true := by decide +kernel' % TT.DC, 'theorem tg8 : tsGood K8 %d D.ts6 = true := by decide +kernel' % TT.DC, 'theorem st0 : streams1 D.K D.wd D.ts6 D.cenSt %d = true := streams1_of tg (by decide +kernel)' % TT.DC, 'theorem hnv : D.body.all C1XL.Ext.noVar = true := by decide +kernel', '']
    def pieces(pcs, T0, K, lok, hS, own, f, tag, g, W, s0, WR=None):

        L = []; byb = {}
        for i, (Pc, d, s) in enumerate(pcs):
            if d['kind'] == 'F': byb.setdefault(tuple(Pc.box), {})[s] = i
        two = {v[0]: v[1] for v in byb.values() if len(v) == 2}; sec = set(two.values())
        for i, (Pc, d, s) in enumerate(pcs):
            if i in sec: continue
            whole = Pc is T0; b = own[0] if whole else bx(Pc.box); q = '%s%d' % (tag, i); cr = own[1] + ' ' + own[2] if whole else 'cen%s rad%s' % (q, q)
            if not whole:
                rw = [P.rows(TT.DC, T0.box[2 * x], T0.box[2 * x + 1], Pc.box[2 * x], Pc.box[2 * x + 1]) for x in range(3)]
                L += ['def cen%s : List (List (ℕ × ℕ)) := [%s]' % (q, ', '.join('[%s]' % ', '.join('(%d, %d)' % w for w in x) for x in Pc.cen)), 'def rad%s : List ℕ := [%s]' % (q, ', '.join(map(str, Pc.rad))), *['def rw%s%s : Rw := %s' % (q, 'uCt'[x], rw[x][1]) for x in range(3)], 'theorem s%s : streams1 %s D.wd D.ts6 cen%s %d = true := streams1_of %s (by decide +kernel)' % (q, K, q, TT.DC, g),
                      'theorem q%s : chkF D.wd D.ts6 %s %s %s %s cen%s rad%s %d rw%su rw%sC rw%st %d = true := by decide +kernel' % (q, own[0], own[1], own[2], b, q, q, TT.DC, q, q, q, (rw[0][0] * rw[1][0] * rw[2][0]) ** TT.DC)]
            if i in two:
                e = pcs[two[i]][1]; L += ['def dd%s : List (List (ℕ × ℕ) × ℕ × ℕ) := %s' % (q, X3.dd(d['d'])), 'theorem chk%s : chkP2 %s %s .%s D.wd D.ts6 %s %s dd%s %s %s %s %s = true := by decide +kernel' % (q, K, lok, cl, b, cr, q, *(X3.hh(x) for x in (d['q'], d['p'], e['q'], e['p'])))]
                for k_, gn, X_ in ((i, 'false', 'A'), (two[i], 'true', 'B')): L += ['theorem k%s%d : PcO .%s %s %s %s :=' % (tag, k_, cl, gn, f, b), '  %s' % ('po_phaseP0 %s (chkP2_%s chk%s)' % (hS, X_, q) if whole else 'po_phaseP %s %s %s s%s q%s (chkP2_%s chk%s)' % (lok, hS, s0, q, q, X_, q))]
                L.append(''); continue
            ty, tx = X3.lean_pc(d); L.append('def pc%s : %s :=\n  %s' % (q, ty, tx))
            if d['kind'] == 'F': L += ['theorem chk%s : chkP1 %s %s .%s %s D.wd D.ts6 %s %s pc%s = true := by decide +kernel' % (q, K, lok, cl, ('false', 'true')[s], b, cr, q), 'theorem k%s : PcO .%s %s %s %s :=' % (q, cl, ('false', 'true')[s], f, b), '  %s' % ('po_phaseP0 %s chk%s' % (hS, q) if whole else 'po_phaseP %s %s %s s%s q%s chk%s' % (lok, hS, s0, q, q, q)), '']; continue
            QT = not W and bool(WR or 'othR' in d); hW = W or WR
            if not hW: L.append('theorem o%s : othChk %s %s .%s D.wd D.ts6 %s %s %s = true := by decide +kernel' % (q, K, lok, cl, b, cr, ' '.join(z(v) for v in d['oth'])) if 'oth' in d else 'theorem o%s : othRe %s %s .%s D.wd D.ts6 %s %s %s %s = true := by decide +kernel' % (q, K, lok, cl, b, cr, X3.dd(d['othR'][0]), X3.hh(d['othR'][1])))
            L += ['theorem chk%s : chkS %s %s .%s D.wd D.ts6 %s %s pc%s = true := by decide +kernel' % (q, K, lok, cl, b, cr, q), 'theorem k%s (neg : Bool) : %s .%s neg %s %s :=' % (q, 'PcQ' if QT else 'PcO', cl, f, b), '  %s' % ('%s %s chk%s %s' % ('pq_coneS0' if QT else 'po_coneS0', hS, q, hW or 'o' + q) if whole else '%s %s %s %s s%s q%s chk%s %s' % (('pq_coneSW' if WR else 'pq_coneS') if QT else 'po_coneSW' if W else 'po_coneS', lok, hS, s0, q, q, q, hW or 'o' + q)), '']
        return L
    def term(t_, g, pcs, tag, sfx, W=None, WR=None):
        if t_[0] == 'leaf': i = t_[1]; c = pcs[i][1]; x = 'k%s%d %s' % (tag, i, g) if c['kind'] == 'C' else 'k%s%d' % (tag, i); return x if c['kind'] == 'C' and not W and (WR or 'othR' in c) else 'pq_of (%s)' % x
        return 'half_%sQ (x1 := %d) (r1 := %d) (x2 := %d) (r2 := %d) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n    (%s)\n    (%s)' % (t_[0], *t_[1], *t_[2], term(t_[3], g, pcs, tag, sfx, W, WR), term(t_[4], g, pcs, tag, sfx, W, WR))
    L += pieces(st['pcs'], TT, 'D.K', 'D.hK', 'D.hS', ('D.c0 D.h0 D.c1 D.h1 D.c2 D.h2', 'D.cenSt', 'D.radN'), F, 'p', 'tg', None, 'st0')
    for k, (R, pcs, s3) in enumerate(st['refs']):
        nm = 'CB2R_%s_%s_%d' % (ns.split('.')[1], base, k); q = 'PK2.' + nm; im, tx = EM.emit(R.cert, cl, nm, TMP); imps += im; PRE += tx; b = bx(R.box); fr = '%s D.wd D.ts6 %s.tsY %s %s.cenSt' % (R.kit, q, b, q); rw = [P.rows(TT.DC, TT.box[2 * x], TT.box[2 * x + 1], R.box[2 * x], R.box[2 * x + 1]) for x in range(3)]; W = None
        L += ['/-! finer tube %d -/' % k, 'theorem hT%d : EKSL.L.TubeH %s %s.radN D.body D.outB := by\n  intro q; obtain ⟨y, h1, h2, h3, -⟩ := %s.tube q; exact ⟨y, h1, h2, h3⟩' % (k, fr, q, q), 'theorem sR%d : streams1 %s D.wd D.ts6 %s.cenSt %d = true := streams1_of tg8 (by decide +kernel)' % (k, R.kit, q, TT.DC), *['def rR%d%s : Rw := %s' % (k, 'uCt'[x], rw[x][1]) for x in range(3)],
              'theorem inc%d : chkF D.wd D.ts6 D.c0 D.h0 D.c1 D.h1 D.c2 D.h2 D.cenSt %s.radN %s %s.cenSt D.radN %d rR%du rR%dC rR%dt %d = true := by decide +kernel' % (k, q, b, q, TT.DC, k, k, k, (rw[0][0] * rw[1][0] * rw[2][0]) ** TT.DC)]
        WR = None
        if s3.get('WR') and any(d['kind'] == 'C' for _, d, _ in pcs): WR = 'hoth%d' % k; L.append('theorem hoth%d : othRe %s %s_lok .%s D.wd D.ts6 %s %s.cenSt %s.rinN %s %s = true := by decide +kernel' % (k, R.kit, R.kit, cl, b, q, q, X3.dd(s3['WR'][0]), X3.hh(s3['WR'][1])))
        if s3.get('W') and any(d['kind'] == 'C' for _, d, _ in pcs): W = 'hoth%d' % k; L.append('theorem hoth%d : othChk %s %s_lok .%s D.wd D.ts6 %s %s.cenSt %s.rinN %s = true := by decide +kernel' % (k, R.kit, R.kit, cl, b, q, q, ' '.join(z(v) for v in s3['W'])))
        L += pieces(pcs, R, R.kit, R.kit + '_lok', 'rfl', (b, q + '.cenSt', q + '.rinN'), fr + ' %s.rinN' % q, 'r%d_' % k, 'tg8', W, 'sR%d' % k, WR)
    def zt(q, s, box):
        g = ('false', 'true')[s]
        if q[0] == 'pz': return 'pw_of (pq_of kp%d)' % q[1]
        if q[0] == 'ref': R, pcs, s3 = st['refs'][q[1]]; return 'pw_ref hnv D.hK D.hS D.hh0 D.hh1 D.hh2 D.htube %s_lok rfl hT%d (fun q y h1 h2 => PK2.CB2R_%s_%s_%d.loc q y h1 h2) st0 sR%d inc%d (by decide +kernel)\n    (%s)' % (R.kit, q[1], ns.split('.')[1], base, q[1], q[1], q[1], term(q[2], g, pcs, 'r%d_' % q[1], 'Q', s3.get('W'), s3.get('WR')))
        return 'half_%sW (x1 := %d) (r1 := %d) (x2 := %d) (r2 := %d) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n    (%s)\n    (%s)' % (q[0], *q[1], *q[2], zt(q[3], s, None), zt(q[4], s, None))
    for s in closed: g = ('false', 'true')[s]; L += ['/-- **side %s, every end mass** -/' % 'AB'[s], 'theorem side%s (T : ℝ) : RLF1.LeafCloseDXrG T (TOGPK.Join.cside .%s D %s) (STRC1.O8.ownC .%s).1 :=' % ('AB'[s], cl, g, cl), '  side_TW T .%s D %s %s' % (cl, coll, g), '  (%s)' % zt(out[s], s, None), '']
    L += ['end', '', 'end %s' % ns, '']; return info, list(dict.fromkeys(imps)), PRE, L
