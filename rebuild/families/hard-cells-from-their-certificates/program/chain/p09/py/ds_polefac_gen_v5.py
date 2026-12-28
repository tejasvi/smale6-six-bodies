import json
import math
import os
import re
import sys
sys.path.insert(0, '@ROOT@/p09/py')
import ds_pf_incl_twin_v1 as IT
import ds_pf_incl3_twin_v1 as I3
import ds_polefac_gen_v2 as G2
import ds_facsub_gen_v2 as FS
import itertools
sys.path.insert(0, '@ROOT@/p09/py/vendor')
import restr_twin_v1 as RT
KI, T, C, E = IT.KI, IT.T, IT.C, IT.E
S = 64
DEGS = (3, 4, 5, 7)


def isqrt_up(n):
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def cdiv(a, b):
    return -(-a // b)


def witnesses(K, regs, env, wR, wI):
    m1 = lambda k, i: T.mag1(K, regs[k][i])
    U2 = lambda k: m1(k, 0) ** 2 + m1(k, 1) ** 2
    loN = lambda x: max(2 * T.nDeg(K, x, 0) - (T.n1(K, x) + x.e), 0)
    L2 = lambda x: loN(x[0]) ** 2 + loN(x[1]) ** 2
    if not (m1(49, 0) <= wR[0] and m1(49, 1) <= wI[0]):
        raise ValueError('chk d0')
    if not (m1(50, 0) <= wR[1] and m1(50, 1) <= wI[1]):
        raise ValueError('chk d1')
    LA2 = L2(regs[31])
    if LA2 <= 0 or not U2(34) * 2 ** (2 * S) <= min(wR[2], wI[2]) ** 2 * LA2:
        raise ValueError('chk d35')
    Lc = math.isqrt(L2(env[14]))
    LA3 = L2(regs[36])
    if LA3 <= 0 or Lc <= 0:
        raise ValueError('chk A3 / c3')
    Wd = isqrt_up(cdiv(U2(39) * 2 ** (4 * S), LA3))
    assert U2(39) * 2 ** (4 * S) <= Wd ** 2 * LA3
    E0 = cdiv(Wd, Lc)
    if not E0 < 2 * Lc:
        raise ValueError('chk root E0')
    E1 = cdiv(Wd, 2 * Lc - E0)
    if not E1 <= min(wR[3], wI[3]):
        raise ValueError('chk u3 %.3f' % (E1 / max(1, min(wR[3], wI[3]))))
    UB4, UR4, La4 = isqrt_up(U2(41)), isqrt_up(U2(44)), math.isqrt(L2(regs[40]))
    if La4 <= 0 or not E1 * UB4 + UR4 * 2 ** S <= min(wR[4], wI[4]) * La4:
        raise ValueError('chk u4')
    UA2, UR5, La5 = isqrt_up(U2(31)), isqrt_up(U2(48)), math.isqrt(L2(regs[45]))
    if La5 <= 0 or not E1 * UA2 + UR5 * 2 ** S <= min(wR[5], wI[5]) * La5:
        raise ValueError('chk u5')
    return [Lc, Wd, E0, E1, UB4, UR4, La4, UA2, UR5, La5]


def main():
    a = sys.argv[1:]
    parf, resf, tabf, polef, sel, tag, srcd, outp = a[:8]
    per, num0, widef = int(a[8]), int(a[9]), a[10]
    if not re.fullmatch(r'[A-Za-z0-9]+', tag):
        raise SystemExit('bad TAG')
    man, sk = outp + '_MANIFEST.tsv', outp + '_SKIP.tsv'
    for f in (man, sk):
        if os.path.exists(f):
            raise SystemExit('exists: ' + f)
    want = None
    if sel != 'ALL':
        want = [x.strip() for x in (open(sel[1:]).read().split() if sel.startswith('@') else sel.split(',')) if x.strip()]
    wset = set(want) if want is not None else None
    wide = {}
    for ln in IT.opn(widef):
        if ln.strip():
            q = json.loads(ln)
            wide[q['cert']] = q
    tab = {}
    with open(tabf, encoding='utf-8') as fh:
        hdr = fh.readline().rstrip('\n').split('\t')
        for ln in fh:
            r = dict(zip(hdr, ln.rstrip('\n').split('\t')))
            if wset is None or r['cert'] in wset:
                tab[r['cert']] = r
    pole = {}
    for f in polef.split(','):
        for ln in IT.opn(f):
            r = json.loads(ln)
            cid = r.get('census_id') or r['id']
            if wset is None or cid in wset:
                pole[cid] = r
    par = {}
    for ln in IT.opn(parf):
        q = json.loads(ln)
        cid = q['id'].split('#')[0]
        if wset is None or cid in wset:
            par[q['id']] = q
    Ks = [T.mk_kit(g, 64, 192) for g in range(13)]
    KR, KC, KI_ = Ks[12], Ks[8], Ks[12]
    certs, skip, seen = [], [], set()
    for ln in IT.opn(resf):
        if not ln.strip():
            continue
        q = json.loads(ln)
        fid = q.get('cert', '')
        cid = fid[:-2] if fid.endswith('#F') else fid
        if wset is not None and cid not in wset:
            continue
        seen.add(cid)
        try:
            if not fid.endswith('#F') or q.get('chart') != 'factored_mix1':
                raise ValueError('not a factored record of a pole certificate')
            r = tab.get(cid)
            if r is None:
                raise ValueError('not in the table')
            m = re.fullmatch(r'([A-Za-z0-9_]+)\.(c[0-9]+)_data', r['data_constant'])
            if not m:
                raise ValueError('data constant ' + r['data_constant'][:40])
            ns, cname = m.group(1), m.group(2)
            P = par.get(fid)
            p = pole.get(cid)
            if P is None or p is None:
                raise ValueError('no parent record' if P is None else 'no pole record')
            o, kt = P.get('orders', {}), P.get('kit', {})
            if (o.get('cdeg'), o.get('ydeg'), o.get('gR'), o.get('gM'), kt.get('S'), kt.get('W')) != (8, 4, 12, 7, 64, 192):
                raise ValueError('orders / kit not 8/4/12/7 S64 W192')
            jobs = q.get('jobs', [])
            if len(jobs) != 1 or len(jobs[0].get('subs', [])) < 1:
                raise ValueError('not one job')
            if jobs[0].get('lifts', '') != 'AB':
                raise ValueError('lifts not AB')
            pc, h = [int(v) for v in P['box']['pc']], [int(v) for v in P['box']['h']]
            pieces, cnt = [], {}
            direct = jobs[0].get('direct') == 1
            if direct and len(jobs[0]['subs']) != 1:
                raise ValueError('direct job with several subs')
            for k, sb in enumerate(jobs[0]['subs']):
                deg = int(sb['deg'])
                if deg not in DEGS:
                    raise ValueError('deg %d' % deg)
                tt, cn = G2.tree_term(sb['tree'], 'AB')
                if sum(cn.values()) != int(sb['leaves']):
                    raise ValueError('leaf count')
                for x_, v_ in cn.items():
                    cnt[x_] = cnt.get(x_, 0) + v_
                path = [(int(ax), bool(up)) for ax, up in sb['path']]
                if direct:
                    if path != [] or [int(v) for v in sb['pc']] != pc or [int(v) for v in sb['h']] != h:
                        raise ValueError('direct sub is not the parent box')
                    pieces.append(dict(n='p1', path=[], deg=deg, tt=tt, own=False))
                else:
                    if not path or any(ax not in (0, 1, 2) for ax, _ in path):
                        raise ValueError('sub path')
                    if len(sb['x0']) != 6 or len(sb['y0']) != 6 or len(sb['rR']) != 6 or len(sb['rI']) != 6:
                        raise ValueError('sub shapes')
                    pieces.append(dict(n='p%d' % (k + 1), path=path, deg=deg, tt=tt, own=True, pc=G2.il(sb['pc']), h=G2.il(sb['h']),
                                       x0=G2.pl(sb['x0']), y0='[' + ', '.join(G2.pl(w) for w in sb['y0']) + ']',
                                       rR=G2.il(sb['rR']), rI=G2.il(sb['rI'])))
            leafp = {p_['n']: 'DSgn.FacSubMix.pieceF_of K%d K%d_lok %s rfl rfl' % (p_['deg'], p_['deg'], p_['n']) for p_ in pieces}
            Tt, Tprf = FS.halving([(p_['n'], p_['path']) for p_ in pieces], leafp)
            deg = max(p_['deg'] for p_ in pieces)
            x0, Y0 = P['seed']['x0'], P['seed']['Y0']
            rR, rI = [int(v) for v in P['radii']['rR']], [int(v) for v in P['radii']['rI']]
            if len(pc) != 3 or len(h) != 3 or len(x0) != 6 or len(Y0) != 6 or len(rR) != 6 or len(rI) != 6 \
                    or any(len(w) != 6 for w in Y0):
                raise ValueError('shapes')
            po = p['orders']
            pcP, hP = [int(v) for v in p['box']['pc']], [int(v) for v in p['box']['h']]
            if len(pcP) != 5 or len(hP) != 5 or pcP[:3] != pc or hP[:3] != h:
                raise ValueError('pole box / factored box differ')
            if pcP[3] % 2 ** 64 or pcP[4] % 2 ** 64 or hP[3] or hP[4] or pcP[2] - abs(hP[2]) <= 0:
                raise ValueError('te / sg slots')
            te, sg = pcP[3] // 2 ** 64, pcP[4] // 2 ** 64
            if te * te != 1 or sg * sg != 1:
                raise ValueError('te / sg')
            W = wide.get(cid)
            if W is None or not W.get('ok') or W.get('depth') not in (0, 1, 2) or W.get('kmd') != 12:
                raise ValueError('no passing V3 wide radii (depth 0, K12)')
            wR, wI = [int(v) for v in W['wide_rR']], [int(v) for v in W['wide_rI']]
            if len(wR) != 6 or len(wI) != 6 or any(wR[j] < rR[j] or wI[j] < rI[j] for j in range(6)):
                raise ValueError('wide radii not above the tight radii')
            XP, _ = C.newton(Ks, 5, 6, po['cdeg'], po['ydeg'], pcP, hP, [tuple(int(v) for v in w) for w in p['seed']['x0']],
                             [[tuple(int(v) for v in w) for w in rr] for rr in p['seed']['Y0']], IT.PRP, IT.OUP)
            XF, _ = C.newton(Ks, 3, 6, o['cdeg'], o['ydeg'], pc, h, [tuple(int(v) for v in w) for w in x0],
                             [[tuple(int(v) for v in w) for w in rr] for rr in Y0], IT.PRF, IT.OUF)
            rRP, rIP = [int(v) for v in p['radii']['rR']], [int(v) for v in p['radii']['rI']]
            envP = E.envMof(KR, KI_, 6, pcP, hP, rRP, rIP, E.xR(KR, KC, XP))
            xF = E.xR(KR, KC, XF)
            env = list(envP) + [T.ccast(KR, KI_, xF[j]) for j in range(6)]
            regs, flag = KI.kvalues(KI_, env, I3.PROG3)
            if not flag:
                raise ValueError('flag false')
            leaves = []
            if W.get('depth') == 0:
                iw = witnesses(KI_, regs, env, wR, wI)
            else:
                iw = None
                dep = W.get('depth')
                for bits in itertools.product((False, True), repeat=3 * dep):
                    pth_l = [(k_ % 3, bits[k_]) for k_ in range(3 * dep)]
                    env_l = env
                    for a_, hi_ in pth_l:
                        env_l = RT.envRestr(KI_, a_, hi_, env_l)
                    regs_l, flag_l = KI.kvalues(KI_, env_l, I3.PROG3)
                    if not flag_l:
                        raise ValueError('flag false on a half')
                    leaves.append((pth_l, witnesses(KI_, regs_l, env_l, wR, wI)))
        except (ValueError, KeyError, TypeError, IndexError) as e:
            skip.append((cid, str(e)))
            continue
        certs.append(dict(cid=cid, mod=r['census_module'], ns=ns, cert=cname, te=te, sg=sg, deg=deg, pieces=pieces, T=Tt, prf=Tprf, cnt=cnt,
                          pc=G2.il(pc), h=G2.il(h), x0=G2.pl(x0), y0='[' + ', '.join(G2.pl(w) for w in Y0) + ']',
                          rR=G2.il(rR), rI=G2.il(rI), wR=G2.il(wR), wI=G2.il(wI), iw=iw, leaves=leaves, order=r.get('order', '')))
    if want is not None:
        skip += [(w, 'not in RESULTS file') for w in want if w not in seen]
        rank = {w: k for k, w in enumerate(want)}
        certs.sort(key=lambda c: rank.get(c['cid'], len(rank)))
    with open(sk, 'w') as fh:
        fh.write('census_id\treason\n')
        for c, w in skip:
            fh.write('%s\t%s\n' % (c, w))
    mods = []
    with open(man, 'w') as fm:
        fm.write('module\tblock\tcensus_id\tcensus_module\tcensus_namespace\tcert\tte\tsg\torder\tdeg\tleaves\tkinds\ttheorems\n')
        for k in range(0, len(certs), per):
            grp = certs[k:k + per]
            mname = 'DSgnPoleFac%s%04dV1' % (tag, num0 + k // per)
            path = os.path.join(srcd, mname + '.lean')
            if os.path.exists(path):
                raise SystemExit('exists: ' + path)
            imps = sorted({c['mod'] for c in grp})
            ns0 = 'DSgn.PoleFacCen.%s%04d' % (tag, num0 + k // per)
            L = ['import DSgnPoleFacV4', 'import MixTMKitLok192V1'] + ['import ' + m for m in imps] + [
                '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option Elab.async false',
                '', '/-! %s (GENERATED by p09/py/ds_polefac_gen_v3.py, layer DSgnPoleFacV3 = the chart lemma pole ->' % mname,
                'factored with the INVERSE-FREE inclusion, maker FOR maker v6): census-route kills of %d POLE census certificates' % len(grp),
                '(old form) through their factored records (maker PF2): per certificate the wide root check (`hW`), the tight piece with',
                'the tree (`p1`), the halving tree of one piece (`hT`), the inclusion (`hI`, kit K12, witnesses `f_iw`), both pole lifts.',
                'Standard axioms only. -/',
                '', 'namespace ' + ns0, '', 'open MixTM5 MixTMC6 MixTMS MixTMKitsW192 DSgn.FacTree', '']
            prints = []
            for j, c in enumerate(grp):
                Pn = '%s.%s' % (c['ns'], c['cert'])
                kinds = ','.join('%s=%d' % (x, c['cnt'][x]) for x in sorted(c['cnt']))
                pargs = '%s_pc %s_h %s_rR %s_rI %s_nw.1' % (Pn, Pn, Pn, Pn, Pn)
                wargs = 'f_pc f_h w_rR w_rI f_nw.1'
                L += ['-- census certificate %s = %s (%s), old pole form, te %d sg %d, order %s; factored record %s#F (PF2), tree deg %d, '
                      'leaves %d (%s); wide radii ds_pf_wide_v3 (depth 0, K12)' % (c['cid'], Pn, c['mod'], c['te'], c['sg'], c['order'],
                                                                             c['cid'], c['deg'], sum(c['cnt'].values()), kinds),
                      'namespace C%d' % j, '',
                      'noncomputable def f_pc : List ℤ := %s' % c['pc'],
                      'noncomputable def f_h : List ℤ := %s' % c['h'],
                      'noncomputable def f_x0 : List (ℤ × ℤ) := %s' % c['x0'],
                      'noncomputable def f_y0 : List (List (ℤ × ℤ)) := %s' % c['y0'],
                      'noncomputable def f_rR : List ℕ := %s' % c['rR'],
                      'noncomputable def f_rI : List ℕ := %s' % c['rI'],
                      'noncomputable def w_rR : List ℕ := %s' % c['wR'],
                      'noncomputable def w_rI : List ℕ := %s' % c['wI'],
                      'noncomputable def f_nw : List CT × List (List CT) := newton Ks 3 6 8 4 f_pc f_h f_x0 f_y0 MixHoTM.RowsFM1.prog '
                      'MixHoTM.RowsFM1.out',
                      'noncomputable def f_tr : QTree := %s' % c['pieces'][0]['tt'] if not c['pieces'][0]['own'] else '-- pieces with own records:',
                      ('def f_iw : DSgn.PoleFac3.IW := ⟨%s⟩' % ', '.join(str(v) for v in c['iw'])) if c['iw'] is not None else '-- inclusion on the 8 halves of the pole box', '',
                      'set_option maxHeartbeats 0 in',
                      'theorem hW : checkE K12 K7 K8 K4 K12_lok K7_lok 3 6 MixHoTM.RowsFM1.prog MixHoTM.RowsFM1.out f_pc f_h w_rR w_rI '
                      'f_nw.1 f_nw.2 = true := by',
                      '  decide +kernel', '',
                      'set_option maxHeartbeats 0 in',
                      ]
                for p_ in c['pieces']:
                    n_ = p_['n']
                    pth = '[' + ', '.join('(%d, %s)' % (ax, 'true' if up else 'false') for ax, up in p_['path']) + ']'
                    if p_['own']:
                        L += ['noncomputable def %s_pc : List ℤ := %s' % (n_, p_['pc']),
                              'noncomputable def %s_h : List ℤ := %s' % (n_, p_['h']),
                              'noncomputable def %s_x0 : List (ℤ × ℤ) := %s' % (n_, p_['x0']),
                              'noncomputable def %s_y0 : List (List (ℤ × ℤ)) := %s' % (n_, p_['y0']),
                              'noncomputable def %s_rR : List ℕ := %s' % (n_, p_['rR']),
                              'noncomputable def %s_rI : List ℕ := %s' % (n_, p_['rI']),
                              'noncomputable def %s_nw : List CT × List (List CT) := newton Ks 3 6 8 4 %s_pc %s_h %s_x0 %s_y0 '
                              'MixHoTM.RowsFM1.prog MixHoTM.RowsFM1.out' % (n_, n_, n_, n_, n_),
                              'noncomputable def %s_tr : QTree := %s' % (n_, p_['tt']), '',
                              'set_option maxHeartbeats 0 in',
                              'theorem %s : DSgn.FacSub.subQF K%d K%d_lok K12 K7 K8 K4 K12_lok K7_lok true true %s %s %s_pc %s_h %s_rR %s_rI '
                              '%s_nw %s_tr = true := by' % (n_, p_['deg'], p_['deg'], wargs, pth, n_, n_, n_, n_, n_, n_),
                              '  decide +kernel', '']
                    else:
                        L += ['set_option maxHeartbeats 0 in',
                              'theorem %s : DSgn.FacSub.subQF K%d K%d_lok K12 K7 K8 K4 K12_lok K7_lok true true %s [] f_pc f_h f_rR f_rI f_nw f_tr = '
                              'true := by' % (n_, p_['deg'], p_['deg'], wargs),
                              '  decide +kernel', '']
                L += [
                      'theorem hT : DSgn.FacSub.SubT.All %s (DSgn.FacSubMix.PieceF K12 K7 K8 K4 K12_lok K7_lok true true %s) := by' % (c['T'], wargs),
                      '  simp only [DSgn.FacSub.SubT.All]',
                      '  exact %s' % c['prf'], '',
                      ]
                if c['iw'] is not None:
                    L += ['set_option maxHeartbeats 0 in',
                          'theorem hI : DSgn.PoleFac3.inclB3 K12 K12 K8 K12_lok (%d) (%d) %s %s f_iw = true := by' % (c['te'], c['sg'], pargs, wargs),
                          '  decide +kernel', '']
                else:
                    lp = {}
                    for k_, (pth_l, iw_l) in enumerate(c['leaves']):
                        ps = '[' + ', '.join('(%d, %s)' % (a_, 'true' if b_ else 'false') for a_, b_ in pth_l) + ']'
                        L += ['def f_iw%d : DSgn.PoleFac3.IW := ⟨%s⟩' % (k_, ', '.join(str(v) for v in iw_l)),
                              'set_option maxHeartbeats 0 in',
                              'theorem hI%d : DSgn.PoleFac4.inclB3S K12 K12 K8 K12_lok (%d) (%d) %s %s %s f_iw%d = true := by' % (
                                  k_, c['te'], c['sg'], pargs, wargs, ps, k_),
                              '  decide +kernel', '']
                        lp['i%d' % k_] = '⟨f_iw%d, hI%d⟩' % (k_, k_)
                    TI, TIprf = FS.halving([('i%d' % k_, pth_l) for k_, (pth_l, _) in enumerate(c['leaves'])], lp)
                    c['TI'] = TI
                    L += ['theorem hTI : DSgn.FacSub.SubT.All %s (fun path => ∃ w : DSgn.PoleFac3.IW, DSgn.PoleFac4.inclB3S K12 K12 K8 K12_lok '
                          '(%d) (%d) %s %s path w = true) := by' % (TI, c['te'], c['sg'], pargs, wargs),
                          '  simp only [DSgn.FacSub.SubT.All]', '  exact %s' % TIprf, '']
                L += [
                      'theorem hD : ∀ ρ2 ρ3 t z, %s_data.Z ρ2 ρ3 t z → DSgn.PoleSq.InPS K12 K8 %s ρ2 ρ3 t z :=' % (Pn, pargs),
                      '  fun _ _ _ _ ⟨u, hu, h0, h1, h2, hz, _⟩ => ⟨u, hu, h0, h1, h2, hz⟩', '']
                for nm, ls, fn in (('killRA', 'liftSetA', 'A'), ('killRB', 'liftSetB', 'B')):
                    if c['iw'] is not None:
                        L += ['theorem %s : M1LA.KillR HVRKM.S2.CoreMirror.QCoreC (M1LA.%s (MixSE.PoleSlot.poleCert %s_data)) :=' % (nm, ls, Pn),
                              '  DSgn.PoleFac3.killR_lift%sPF3 %s_data K12 K7 K8 K4 K12 K12_lok K7_lok K12_lok rfl rfl rfl rfl MixTMS.rowsFM1_ok (%d) (%d) %s %s '
                              'f_nw.2 true true' % (fn, Pn, c['te'], c['sg'], pargs, wargs),
                              '    %s f_iw hW hT hI hD (fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) ⟨rfl, rfl⟩ rfl rfl' % c['T'], '']
                    else:
                        L += ['theorem %s : M1LA.KillR HVRKM.S2.CoreMirror.QCoreC (M1LA.%s (MixSE.PoleSlot.poleCert %s_data)) :=' % (nm, ls, Pn),
                              '  DSgn.PoleFac4.killR_lift%sPF4 %s_data K12 K7 K8 K4 K12 K12_lok K7_lok K12_lok rfl rfl rfl rfl MixTMS.rowsFM1_ok (%d) (%d) %s %s '
                              'f_nw.2 true true' % (fn, Pn, c['te'], c['sg'], pargs, wargs),
                              '    %s %s hW hT hTI hD (fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) ⟨rfl, rfl⟩ rfl rfl' % (c['T'], c['TI']), '']
                    prints.append('#print axioms %s.C%d.%s' % (ns0, j, nm))
                L += ['end C%d' % j, '']
                fm.write('\t'.join(map(str, (mname, 'C%d' % j, c['cid'], c['mod'], c['ns'], c['cert'], c['te'], c['sg'], c['order'], c['deg'],
                                             sum(c['cnt'].values()), kinds, '%s.C%d.killRA,%s.C%d.killRB' % (ns0, j, ns0, j)))) + '\n')
            L += ['end ' + ns0, ''] + prints
            with open(path, 'w', encoding='utf-8') as fo:
                fo.write('\n'.join(L) + '\n')
            mods.append(mname)
    print('GEN_DONE certs %d modules %d skipped %d' % (len(certs), len(mods), len(skip)))
    for m in mods:
        print('MODULE', m)


if __name__ == '__main__':
    main()
