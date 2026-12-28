import glob, gzip, hashlib, importlib.util, json, os, re, sys
os.environ.setdefault('K1_ANGK', '2.6'); T_ = os.environ.get('VM_TOOLS', __import__('os').environ['LIBROOT'] + '/part24/tools') + '/'
os.environ.setdefault('K1_EMIT10', __import__('os').environ['LIBROOT'] + '/part16/k1kit_v7w/k1_emit_v10.py')
_s = importlib.util.spec_from_file_location('k1_emit_cs1b_v8', T_ + 'k1_emit_cs1b_v8.py'); V8 = importlib.util.module_from_spec(_s); _s.loader.exec_module(V8); V7 = V8.V7
OPEN = 'open MixTM5 MixTMC6 MixTMS MixTMKitsW192 MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.Chk MixHoTM.KG MixHoTM.KEval MixHoTM.DblKit MixHoTM.DblRestr MIXC T85BP1 MixFact MixSE C1PL CBL1.DeadNoDc HA1.GK DQ1bBK.DF DQ1bBK.DFU DQ1bBK.DFLt DQ1bBK.DFR DQ1bBK.PH1'

I_ = r'(\(-\d+\)|\d+)'

def Z_(x):
    v = int(x.strip('()')); return '(Int.ofNat (nat_lit %d))' % v if v >= 0 else '(Int.negSucc (nat_lit %d))' % (-v - 1)

def N_(x):
    return '(nat_lit %d)' % int(x)

def raw(t):
    t = re.sub(r'\((\d+), %s, %s, (\d+), (\d+), (\d+)\)' % (I_, I_), lambda m: '(%s, %s, %s, %s, %s, %s)' % (N_(m[1]), Z_(m[2]), Z_(m[3]), N_(m[4]), N_(m[5]), N_(m[6])), t)
    t = re.sub(r'\.cst %s %s' % (I_, I_), lambda m: '.cst %s %s' % (Z_(m[1]), Z_(m[2])), t); t = re.sub(r'\.var (\d+)', lambda m: '.var ' + N_(m[1]), t)
    t = re.sub(r'\b(d0|d1|d2|dw) := (\d+)', lambda m: '%s := %s' % (m[1], N_(m[2])), t); t = re.sub(r'\by1 := %s' % I_, lambda m: 'y1 := ' + Z_(m[1]), t)
    t = re.sub(r'\bexL := \[([^\]]*)\]', lambda m: 'exL := [%s]' % ', '.join(Z_(v) for v in m[1].split(', ') if v), t)
    return re.sub(r'\bshs := \[([^\]]*)\]', lambda m: 'shs := [%s]' % ', '.join(N_(v) for v in m[1].split(', ') if v), t)

def rawdz(t):
    t = raw(t)
    t = re.sub(r'\b(c[0-3]|K0|KT|vr|vi) := %s(?=[, }])' % I_, lambda m: '%s := %s' % (m[1], Z_(m[2])), t); return re.sub(r'\b(kd|pv|Lf|mf|yf|td|ld) := (\d+)', lambda m: '%s := %s' % (m[1], N_(m[2])), t)

W6 = dict(rec=float(os.environ.get('SZ_SH', 13)), ang=8.0, up=4.3, ph=1.1, m=0.4, node=0.3)

def w6(t):
    return sum(W6[k] * t.count('(.%s ' % k) for k in ('ang', 'up', 'ph', 'm', 'node'))

def raw6(t):
    t = re.sub(r'\((\d+), %s, %s, (\d+), (\d+), (\d+)\)' % (I_, I_), lambda m: '(%s, %s, %s, %s, %s, %s)' % (N_(m[1]), Z_(m[2]), Z_(m[3]), N_(m[4]), N_(m[5]), N_(m[6])), t)
    t = re.sub(r'\bexL := \[([^\]]*)\]', lambda m: 'exL := [%s]' % ', '.join(Z_(v) for v in m[1].split(', ') if v), t)
    return re.sub(r'\bshs := \[([^\]]*)\]', lambda m: 'shs := [%s]' % ', '.join(N_(v) for v in m[1].split(', ') if v), t)

_W, _SW = [192], [None]

def nwtext(r):
    if _SW[0] is None:
        sp = importlib.util.spec_from_file_location('sw3', os.environ.get('K1_SW3', __import__('os').environ['LIBROOT'] + '/part25/k1/v6lean/tools/k1_emit_sw3.py')); os.environ.setdefault('K1_KIT', __import__('os').environ['LIBROOT'] + '/part16/k1kit_v7')
        _SW[0] = importlib.util.module_from_spec(sp); sp.loader.exec_module(_SW[0])
    return '(%s, %s)' % _SW[0].nw_text(r, _W[0])

_CEN = {}

def cenrec(cid):
    if not _CEN:
        for f in os.environ['VM_CENS'].split(','):
            for ln in opn(f):
                i = ln.find('"id": "') + 7; _CEN.setdefault(ln[i:ln.index('"', i)], ln)
    return json.loads(_CEN[cid])

def recdefs(G, z, nm, r):
    rad = r['radii']; L = ['noncomputable def %s_pc : List ℤ := %s' % (nm, G.ilist([int(v) for v in r['box']['pc']])), 'noncomputable def %s_h : List ℤ := %s' % (nm, G.ilist([int(v) for v in r['box']['h']])),
         'noncomputable def %s_rR : List ℕ := %s' % (nm, G.ilist([int(v) for v in rad['rR']])), 'noncomputable def %s_rI : List ℕ := %s' % (nm, G.ilist([int(v) for v in rad['rI']]))]
    if os.environ.get('VM_NW', '1') == '1': return L + ['noncomputable def %s_nw : List CT × List (List CT) := %s' % (nm, nwtext(r))]
    return L + ['noncomputable def %s_x0 : List (ℤ × ℤ) := [%s]' % (nm, ', '.join(z(u) for u in r['seed']['x0'])), 'noncomputable def %s_y0 : List (List (ℤ × ℤ)) := [%s]' % (nm, ', '.join('[%s]' % ', '.join(z(u) for u in row) for row in r['seed']['Y0'])),
                'noncomputable def %s_nw : List CT × List (List CT) := newton Ks 3 6 8 4 %s_pc %s_h %s_x0 %s_y0 MixHoTM.RowsFM1.prog MixHoTM.RowsFM1.out' % ((nm,) * 5)]

def subt(paths):
    idx = {p: i for i, p in enumerate(paths)}; assert len(idx) == len(paths)

    def go(pre):
        if pre in idx: return '.leaf', '@%d@' % idx[pre]
        below = [p for p in paths if p[:len(pre)] == pre and len(p) > len(pre)]; assert below, ('no part below', pre); axes = {p[len(pre)][0] for p in below}; assert len(axes) == 1, (pre, axes); ax = axes.pop()
        lt, lp = go(pre + ((ax, False),)); ht, hp = go(pre + ((ax, True),)); return '(.split %d %s %s)' % (ax, lt, ht), '⟨%s, %s⟩' % (lp, hp)
    return go(())

KW = 'MixTMKitsS128W512.K7'; DZC, DZM, LIMZ = float(os.environ.get('VM_DZC', 6)), float(os.environ.get('VM_DZM', 1.5)), float(os.environ.get('VM_LEAFS', 25))

class G:
    @staticmethod
    def ilist(v): return '[%s]' % ', '.join(str(int(x)) if int(x) >= 0 else '(%d)' % int(x) for x in v)

    @staticmethod
    def lpath(p): return '[%s]' % ', '.join('(%d, %s)' % (int(a), 'true' if b else 'false') for a, b in p)

def z(u): return '(%s, %s)' % tuple(str(int(v)) if int(v) >= 0 else '(%d)' % int(v) for v in u)

def opn(f): return gzip.open(f, 'rt') if f.endswith('.gz') else open(f)

NUM = re.compile(r'^(set_option maxHeartbeats 0 in )?noncomputable def ')

PCS = os.environ.get('VM_PIECES') == '1'
def k5(d, tx):
    if not PCS and not any('kd := 5' in y for p in d['parts'] if p['kind'] in ('mx', 'hz') for y in p['leaves']): return tx
    for a, b in (('CFEL.partMXf_of ', 'CFEM.partMXg_of '), ('CFEL.mxChk ', 'CFEM.mxChkM '), ('CFEL.keMix ', 'CFEM.keMixM '), ('CFEL.kill_mix_all ', 'CFEM.kill_mix_allM ')): tx = tx.replace(a, b)
    return tx

def lift(d, pkg, OK):
    if PCS: d = dict(d, parts=[p for p in d['parts'] if 'stub' not in p]); assert d['parts'], ('no real piece', d['cert_id'])
    assert all('stub' not in p for p in d['parts']), ('stub in the place of a piece', d['cert_id'], d['lift'])
    _W[0] = int(d['W'])
    WK = {192: ('MixTMKitsW192', 'DQ1bBK.WD.wideOK_K7'), 160: ('MixTMKits5', 'SMK1.wideOK_K7_160')}[int(d['W'])]
    con = '%s.%s' % (d['ns'], d['cert']); wide = 'wR' in d; q = lambda x: 'cen_w' + x[1] if wide and x in ('rR', 'rI') else '%s_%s' % (con, x); lf, cst = ('false', 'DQ1bBK.DF.SCi') if d['lift'] == 'A' else ('true', '(-DQ1bBK.DF.SCi)')
    key = '%s_%s%s' % (re.sub(r'[^A-Za-z0-9_]', '_', d['module'][len('MixTMCensus'):] if d['module'].startswith('MixTMCensus') else d['module']), d['cert'], d['lift'] + ('_' + d['tag'] if d.get('tag') else '')); mod = '%s.%s' % (pkg, key); H, A = 'set_option maxHeartbeats 0 in', V7.A
    al0 = '(%s.alF true)' % A; parC = '%s %s %s %s %s.1' % (q('pc'), q('h'), q('rR'), q('rI'), q('nw')); par0 = '%s %s %s %s cen_X' % (q('pc'), q('h'), q('rR'), q('rI')); par = '%s none %s' % (par0, al0); k6 = 'K12 K7 K8 K4 K12_lok K7_lok'; nwtext(cenrec(d['cert_id'])); cx = _SW[0].nw_text(cenrec(d['cert_id']), _W[0])[0]; est, big, npc = 6.0, 0.0, 0; out = ['noncomputable def cen_X : List CT := %s' % cx, H, 'theorem cen_ok : SMK1.TJE.xeqB K12 K8 %s.1 cen_X = true := by decide +kernel' % q('nw'), ''] + (['noncomputable def cen_wR : List ℕ := %s' % G.ilist([int(v) for v in d['wR']]), 'noncomputable def cen_wI : List ℕ := %s' % G.ilist([int(v) for v in d['wI']]), 'theorem cen_wle : RCWID.wideB %s_rR %s_rI cen_wR cen_wI = true := by decide +kernel' % (con, con), H, 'theorem cen_wok : checkE K12 K7 K8 K4 K12_lok K7_lok 3 6 MixHoTM.RowsFM1.prog MixHoTM.RowsFM1.out %s_pc %s_h cen_wR cen_wI %s_nw.1 %s_nw.2 = true := by decide +kernel' % ((con,) * 4), ''] if wide else [])
    f23 = lambda p: p['kind'] == 'dz' and (p.get('prog') or d.get('prog')) == 'far23'; has23 = any(f23(p) for p in d['parts']); far = lambda p: p['kind'] == 'dz' and (p.get('prog') or d.get('prog')) == 'far'; hasfar = has23 or any(far(p) for p in d['parts']); mxp = lambda p: p['kind'] in ('mx', 'hz'); hasmx = any(mxp(p) for p in d['parts'])
    assert all((p.get('prog') or d.get('prog') or 'far') in ('far', 'far23') for p in d['parts'] if p['kind'] == 'dz'), 'a direction leaf of a program without Lean kind'
    lp = lambda p: V7.E10.lpath([(int(a), bool(h)) for a, h in p]); full, term, cen = [], [], []
    for i, p in enumerate(d['parts']):
        full.append(tuple((int(a), bool(h)) for a, h in p['path']))
        if p['kind'] == 'pair': term.append('Or.inl o%d_ok' % i); continue
        if mxp(p): term.append('Or.inr (Or.inr (Or.inr (Or.inl z%d_ok)))' % i); continue
        if p['kind'] == 'dz': term.append('Or.inr (Or.inr (Or.inl z%d_ok))' % i if f23(p) else 'Or.inr (Or.inl z%d_ok)' % i if far(p) else 'Or.inl z%d_ok' % i); continue
        c = V7.parse(p['tree'])[0]['c']
        if not p['rec']: cen.append((i, c)); term.append('Or.inr (Or.inr (Or.inl ⟨_, p%d⟩))' % i); continue
        term.append('Or.inr (Or.inl ⟨_, _, _, _, _, _, p%d⟩)' % i); out += recdefs(G, z, 'p%d' % i, p['rec']); pp = 'p%d_pc p%d_h p%d_rR p%d_rI p%d_nw' % ((i,) * 5); stmt = '%s.sub5 %s %s %s %s %s p%d_t' % (A, k6, par, lp(p['path']), pp, cst, i)
        if V7.COST['cert'] + c <= V7.LIM:
            out += [H, 'noncomputable def p%d_t : %s.K5 := %s' % (i, A, p['tree']), H, 'theorem p%d : %s = true := by decide +kernel' % (i, stmt), '']; est += V7.COST['cert'] + c; big = max(big, V7.COST['cert'] + c); continue
        zp = V7.Pieces(i, p['tree'], cst, '(CS1BK1S.Split.envT K12 K7 K8 %s)' % pp, 'none', al0); ck, zp.proof = V7.checks('p%d' % i, [zp.prop(j) for j in range(len(zp.items))], [x[4] for x in zp.items]); npc += 1
        out += zp.defs() + [H, 'theorem p%d_b0 : CS1BK1S.Split.baseB %s %s %s %s = true := by decide +kernel' % (i, k6, par0, lp(p['path']), pp)] + ck + ['theorem p%d : %s = true := %s.sub5_of p%d_b0 %s' % (i, stmt, V7.S, i, zp.pf(zp.t)), '']
        bn = [5. + sum(zp.items[j][4] for j in g) for g in V7.pack([x[4] for x in zp.items])]; est += V7.COST['cert'] + sum(bn); big = max([big] + bn)
    if cen:
        st6 = lambda i: '%s.sub05 K12 K7 K8 K7_lok %s %s %s p%d_t' % (A, par, lp(d['parts'][i]['path']), cst, i)
        if 5. + sum(c for _, c in cen) <= V7.LIM:
            for i, _ in cen: out += [H, 'noncomputable def p%d_t : %s.K5 := %s' % (i, A, d['parts'][i]['tree'])]
            e = st6(cen[-1][0])
            for i, _ in cen[-2::-1]: e = '(%s && %s)' % (st6(i), e)
            out += [H, 'theorem c0 : %s = true := by decide +kernel' % e]; h = 'c0'
            for n, (i, _) in enumerate(cen):
                if n == len(cen) - 1: out.append('theorem p%d : %s = true := %s' % (i, st6(i), h))
                else: out.append('theorem p%d : %s = true := ((Bool.and_eq_true _ _).mp %s).1' % (i, st6(i), h)); h = '((Bool.and_eq_true _ _).mp %s).2' % h
            est += 5. + sum(c for _, c in cen); big = max(big, 5. + sum(c for _, c in cen))
        else:
            zs = {i: V7.Pieces(i, d['parts'][i]['tree'], cst, '(CS1BK1S.Split4.env0 K12 K7 K8 %s %s)' % (par0, lp(d['parts'][i]['path'])), 'none', al0) for i, _ in cen}; idx = [(i, j) for i, _ in cen for j in range(len(zs[i].items))]; cs = [zs[i].items[j][4] for i, j in idx]; npc += 1
            ck, pr = V7.checks('c0', [zs[i].prop(j) for i, j in idx], cs)
            for k, (i, j) in enumerate(idx): zs[i].proof[j] = pr[k]
            for i, _ in cen: out += zs[i].defs()
            out += ck + ['theorem p%d : %s = true := %s.sub05_of (by decide) %s' % (i, st6(i), V7.S, zs[i].pf(zs[i].t)) for i, _ in cen]; bn = [5. + sum(cs[j] for j in g) for g in V7.pack(cs)]; est += sum(bn); big = max([big] + bn)
    out = [raw6(V8.to6(x)) if NUM.match(x) else V8.to6(x) for x in out]
    for i, p in enumerate(d['parts']):
        if p['kind'] != 'pair': continue
        nm = 'o%d' % i; n = len(p['leaves']); path = G.lpath(p['path']); out += recdefs(G, z, nm, p['rec']) + ['noncomputable def %s_t : CBL1.DeadNoDc.DT := %s' % (nm, p['tree'])]
        assert all(x.startswith(('.m ', '.pc ', '.ps ')) for x in p['leaves']), ('leaf kind without a Lean form', d['cert_id'], [x[:6] for x in p['leaves']])
        for k, x in enumerate(p['leaves']):
            out += [H, 'noncomputable def %s_a%d : DSgn.FacPart.Lf := %s' % (nm, k, raw(x)), H, 'theorem %s_c%d : [%s_a%d].all (DSgn.FacPart.lchk K12 K7 K8 %s K7_lok %s_lok %s_pc %s_h %s_rR %s_rI %s_nw.1 %s) = true := by decide +kernel' % (nm, k, nm, k, KW, KW, nm, nm, nm, nm, nm, cst)]; est += 4. if x.startswith('.m') else 27.
        out += ['noncomputable def %s_L : List (List DSgn.FacPart.Lf) := [%s]' % (nm, ', '.join('[%s_a%d]' % (nm, k) for k in range(n))), H, 'theorem %s_hc : checkE %s 3 6 MixHoTM.RowsFM1.prog MixHoTM.RowsFM1.out %s_pc %s_h %s_rR %s_rI %s_nw.1 %s_nw.2 = true := by decide +kernel' % (nm, k6, nm, nm, nm, nm, nm, nm),
                'theorem %s_hpb : MixHoTM1h1.KInclK.parBk 3 %s %s %s %s_pc %s_h = true := by decide +kernel' % (nm, path, q('pc'), q('h'), nm, nm), H,
                'theorem %s_hct : MixHoTM.KrawInclChk.contB K12 K8 K8 6 cen_X %s_nw.1 %s %s_rR %s_rI %s %s = true := by decide +kernel' % (nm, nm, path, nm, nm, q('rR'), q('rI')), 'theorem %s_hv : DSgn.FacPart.covB %s_t %s_L.flatten = true := by decide +kernel' % (nm, nm, nm),
                'theorem %s_hl : ∀ x ∈ %s_L, x.all (DSgn.FacPart.lchk K12 K7 K8 %s K7_lok %s_lok %s_pc %s_h %s_rR %s_rI %s_nw.1 %s) = true := by' % (nm, nm, KW, KW, nm, nm, nm, nm, nm, cst), '  intro x hx', '  simp only [%s_L, List.mem_cons, List.mem_nil_iff, or_false] at hx' % nm,
                '  rcases hx with %s' % ' | '.join(['rfl'] * n), '  exacts [%s]' % ', '.join('%s_c%d' % (nm, k) for k in range(n)), 'theorem %s_ok : DSgn.FacPart.PartF K12 K7 K8 K4 %s K12_lok K7_lok %s_lok %s %s %s :=' % (nm, KW, KW, par0, cst, path),
                '  ⟨%s_pc, %s_h, %s_rR, %s_rI, %s_nw, %s_t, %s_L, %s_hc, rfl, %s_hpb, %s_hct, %s_hv, %s_hl⟩' % ((nm,) * 12), '']; est += 14.; big = max(big, 27.)
    hasdz = True; kz = 'K12 K7 K8 K4 K5 K12_lok K7_lok K5_lok'
    for i, p in enumerate(d['parts']):
        if p['kind'] != 'dz': continue
        nm = 'z%d' % i; path = G.lpath(p['path']); assert all(x.startswith(('.dz {', '.a (.m ')) for x in p['leaves']), ('dz piece', d['cert_id'], [x[:8] for x in p['leaves']])
        if p['tree'] != '.leaf' or len(p['leaves']) != 1:
            n = len(p['leaves']); cl = [DZC * x.count('{ rg := ') if x.startswith('.dz') else DZM for x in p['leaves']]; gs, cu, cc = [], [], 0.0
            for k in range(n):
                if cu and cc + cl[k] > LIMZ: gs.append(cu); cu, cc = [], 0.0
                cu.append(k); cc += cl[k]
            gs.append(cu); all_ = '(fun y => SMK1.TJE.keDZ.chk K5 K5_lok %s y (PHCR.castE9 K7 K5 (envB K12 K7 K8 %s_pc %s_h %s_rR %s_rI %s_nw.1 (SMK1.TJE.keDZ.path y))))' % (cst, nm, nm, nm, nm, nm)
            out += recdefs(G, z, nm, p['rec']) + ['noncomputable def %s_t : CBL1.DeadNoDc.DT := %s' % (nm, p['tree'])]
            for k, x in enumerate(p['leaves']): out += [H, 'noncomputable def %s_a%d : CFD9.LeafD := %s' % (nm, k, rawdz(x))]
            for g, ks in enumerate(gs): out += [H, 'theorem %s_c%d : [%s].all %s = true := by decide +kernel' % (nm, g, ', '.join('%s_a%d' % (nm, k) for k in ks), all_)]
            out += ['noncomputable def %s_L : List (List CFD9.LeafD) := [%s]' % (nm, ', '.join('[%s]' % ', '.join('%s_a%d' % (nm, k) for k in ks) for ks in gs)),
                    H, 'theorem %s_hc : checkE %s 3 6 MixHoTM.RowsFM1.prog MixHoTM.RowsFM1.out %s_pc %s_h %s_rR %s_rI %s_nw.1 %s_nw.2 = true := by decide +kernel' % (nm, k6, nm, nm, nm, nm, nm, nm),
                    'theorem %s_hpb : MixHoTM1h1.KInclK.parBk 3 %s %s %s %s_pc %s_h = true := by decide +kernel' % (nm, path, q('pc'), q('h'), nm, nm), H,
                    'theorem %s_hct : MixHoTM.KrawInclChk.contB K12 K8 K8 6 cen_X %s_nw.1 %s %s_rR %s_rI %s %s = true := by decide +kernel' % (nm, nm, path, nm, nm, q('rR'), q('rI')),
                    'theorem %s_hv : (CBL1.DeadNoDc.leafPaths %s_t).all (fun p => %s_L.flatten.any (fun lf => decide (SMK1.TJE.keDZ.path lf = p))) = true := by decide +kernel' % (nm, nm, nm),
                    'theorem %s_hl : ∀ x ∈ %s_L, x.all %s = true := by' % (nm, nm, all_), '  intro x hx', '  simp only [%s_L, List.mem_cons, List.mem_nil_iff, or_false] at hx' % nm, '  rcases hx with %s' % ' | '.join(['rfl'] * len(gs)), '  exacts [%s]' % ', '.join('%s_c%d' % (nm, g) for g in range(len(gs))),
                    'theorem %s_ok : SMK1.TJE.PartE SMK1.TJE.keDZ %s %s %s %s :=' % (nm, kz, par0, cst, path), '  CFDG.partDZ_of %s_pc %s_h %s_rR %s_rI %s_nw %s_t %s_L %s_hc rfl %s_hpb %s_hct %s_hv %s_hl' % ((nm,) * 12), '']
            est += 6. + sum(cl); big = max([big] + [sum(cl[k] for k in ks) for ks in gs]); continue
        out += recdefs(G, z, nm, p['rec']) + [H, 'noncomputable def %s_a : CFD9.LeafD := %s' % (nm, rawdz(p['leaves'][0])), H, 'theorem %s_c : SMK1.TJE.keDZ.chk K5 K5_lok %s %s_a (PHCR.castE9 K7 K5 (envB K12 K7 K8 %s_pc %s_h %s_rR %s_rI %s_nw.1 (SMK1.TJE.keDZ.path %s_a))) = true := by decide +kernel' % (nm, cst, nm, nm, nm, nm, nm, nm, nm),
                H, 'theorem %s_hc : checkE %s 3 6 MixHoTM.RowsFM1.prog MixHoTM.RowsFM1.out %s_pc %s_h %s_rR %s_rI %s_nw.1 %s_nw.2 = true := by decide +kernel' % (nm, k6, nm, nm, nm, nm, nm, nm),
                'theorem %s_hpb : MixHoTM1h1.KInclK.parBk 3 %s %s %s %s_pc %s_h = true := by decide +kernel' % (nm, path, q('pc'), q('h'), nm, nm), H,
                'theorem %s_hct : MixHoTM.KrawInclChk.contB K12 K8 K8 6 cen_X %s_nw.1 %s %s_rR %s_rI %s %s = true := by decide +kernel' % (nm, nm, path, nm, nm, q('rR'), q('rI')),
                'theorem %s_ok : SMK1.TJE.PartE SMK1.TJE.keDZ %s %s %s %s :=' % (nm, kz, par0, cst, path), '  SMK1.TJE.partE_one SMK1.TJE.keDZ %s_pc %s_h %s_rR %s_rI %s_nw %s_a %s_hc rfl %s_hpb %s_hct rfl %s_c' % ((nm,) * 10), '']
        c = 22. * p['leaves'][0].count('{ rg := ') + 5.; est += 14. + c; big = max(big, c)
    for i, p in enumerate(d['parts']):
        if not mxp(p): continue
        nm = 'z%d' % i; path = G.lpath(p['path']); LV = [x if p['kind'] == 'mx' else 'Sum.inr (%s)' % x for x in p['leaves']]; assert all(re.match(r'Sum\.inl \{|Sum\.inr \(\.(dz|df|hz) \(', x) for x in LV), ('mx piece', d['cert_id'], [x[:20] for x in LV]); n = len(LV)
        nr = lambda x: x.count('{ rg := '); cl = [DZM if '.a (' in x[:24] else (12. if x.startswith('Sum.inr (.hz') else DZC) * max(1, nr(x)) for x in LV]; gs, cu, cc = [], [], 0.0
        for k in range(n):
            if cu and cc + cl[k] > LIMZ: gs.append(cu); cu, cc = [], 0.0
            cu.append(k); cc += cl[k]
        gs.append(cu); all_ = '(fun y => CFEL.mxChk K5 K5_lok %s y (PHCR.castE9 K7 K5 (envB K12 K7 K8 %s_pc %s_h %s_rR %s_rI %s_nw.1 (CFEL.mxPath y))))' % (cst, nm, nm, nm, nm, nm)
        out += recdefs(G, z, nm, p['rec']) + ['noncomputable def %s_t : CBL1.DeadNoDc.DT := %s' % (nm, p['tree'])]
        for k, x in enumerate(LV): out += [H, 'noncomputable def %s_a%d : CFEL.LfMX := %s' % (nm, k, rawdz(x).replace('Sum.inr (.', 'Sum.inr (PHZ1.LfH4.', 1).replace('Sum.inl {', 'Sum.inl (show CFEL.LeafEL from {', 1) + (')' if x.startswith('Sum.inl') else ''))]
        for g, ks in enumerate(gs): out += [H, 'theorem %s_c%d : [%s].all %s = true := by decide +kernel' % (nm, g, ', '.join('%s_a%d' % (nm, k) for k in ks), all_)]
        out += ['noncomputable def %s_L : List (List CFEL.LfMX) := [%s]' % (nm, ', '.join('[%s]' % ', '.join('%s_a%d' % (nm, k) for k in ks) for ks in gs)),
                H, 'theorem %s_hc : checkE %s 3 6 MixHoTM.RowsFM1.prog MixHoTM.RowsFM1.out %s_pc %s_h %s_rR %s_rI %s_nw.1 %s_nw.2 = true := by decide +kernel' % (nm, k6, nm, nm, nm, nm, nm, nm),
                'theorem %s_hpb : MixHoTM1h1.KInclK.parBk 3 %s %s %s %s_pc %s_h = true := by decide +kernel' % (nm, path, q('pc'), q('h'), nm, nm), H,
                'theorem %s_hct : MixHoTM.KrawInclChk.contB K12 K8 K8 6 cen_X %s_nw.1 %s %s_rR %s_rI %s %s = true := by decide +kernel' % (nm, nm, path, nm, nm, q('rR'), q('rI')),
                'theorem %s_hv : (CBL1.DeadNoDc.leafPaths %s_t).all (fun p => %s_L.flatten.any (fun lf => decide (CFEL.mxPath lf = p))) = true := by decide +kernel' % (nm, nm, nm),
                'theorem %s_hl : ∀ x ∈ %s_L, x.all %s = true := by' % (nm, nm, all_), '  intro x hx', '  simp only [%s_L, List.mem_cons, List.mem_nil_iff, or_false] at hx' % nm, '  rcases hx with %s' % ' | '.join(['rfl'] * len(gs)), '  exacts [%s]' % ', '.join('%s_c%d' % (nm, g) for g in range(len(gs))),
                'theorem %s_ok : SMK1.TJE.PartE CFEL.keMix %s %s %s %s :=' % (nm, kz, par0, cst, path), '  CFEL.partMXf_of %s_pc %s_h %s_rR %s_rI %s_nw %s_t %s_L %s_hc rfl %s_hpb %s_hct %s_hv %s_hl' % ((nm,) * 12), '']
        est += 6. + sum(cl); big = max([big] + [sum(cl[k] for k in ks) for ks in gs])
    if hasfar:
        fz = {'z%d' % i for i, p in enumerate(d['parts']) if far(p)}; f3 = {'z%d' % i for i, p in enumerate(d['parts']) if f23(p)}
        for n, x in enumerate(out):
            m = re.match(r'(?:theorem (z\d+)_|  SMK1\.TJE\.partE_one SMK1\.TJE\.keDZ (z\d+)_pc|  CFDG\.partDZ_of (z\d+)_pc)', x); w = m and (m[1] or m[2] or m[3])
            if w in f3: out[n] = x.replace('SMK1.TJE.keDZ.chk', 'CFX23.dChkM23').replace('SMK1.TJE.keDZ.path', 'CFD9.LeafD.path').replace('SMK1.TJE.partE_one SMK1.TJE.keDZ', 'CFX23.partDM23_one').replace('CFDG.partDZ_of', 'CFX23.partDM23_of').replace('SMK1.TJE.PartE SMK1.TJE.keDZ', 'SMK1.TJE.PartE CFX23.keDM23')
            if w in fz: out[n] = x.replace('SMK1.TJE.keDZ.chk', 'CFDF4.dChkF').replace('SMK1.TJE.keDZ.path', 'CFD9.LeafD.path').replace('SMK1.TJE.partE_one SMK1.TJE.keDZ', 'CFDF4.partDF_one').replace('CFDG.partDZ_of', 'CFDF4.partDF_of').replace('SMK1.TJE.PartE SMK1.TJE.keDZ', 'SMK1.TJE.PartE CFDF4.keDF')
    if hasmx: term = [t if d['parts'][i]['kind'] in ('dz', 'mx', 'hz') else 'Or.inr (Or.inr (Or.inr (Or.inr (%s))))' % t for i, t in enumerate(term)]
    elif hasdz: term = [t if d['parts'][i]['kind'] == 'dz' else 'Or.inr (Or.inr (Or.inr (%s)))' % t if has23 else 'Or.inr (Or.inr (%s))' % t if hasfar else 'Or.inr (%s)' % t for i, t in enumerate(term)]
    if PCS:
        kits = 'K12 K7 K8 K4 %s K12_lok K7_lok %s_lok' % (KW, KW); fk = ['SMK1.TJE.PartE %s %s %s %s path' % (ke, kz, par0, cst) for ke in ('SMK1.TJE.keDZ', 'CFDF4.keDF', 'CFX23.keDM23', 'CFEL.keMix')] + ['PHSZ.P1C.Mix.PartDS3 %s %s %s path' % (kits, par0, cst)]; ix = lambda i, p: 3 if mxp(p) else 2 if f23(p) else 1 if far(p) else 0 if p['kind'] == 'dz' else 4
        pf = lambda i, p, t: ('Or.inr (' * ix(i, p) + ('Or.inl ' if ix(i, p) < 4 else '') + ('z%d_ok' % i if ix(i, p) < 4 else '(%s)' % t) + ')' * ix(i, p)); pt = [pf(i, p, t) for i, (p, t) in enumerate(zip(d['parts'], term))]
        out += ['/-- a piece at `path` by any of the five kinds of `CFEL.kill_mix_all` -/', 'def Fp (path : List (ℕ × Bool)) : Prop :=', '  ' + ' ∨ '.join(fk), '', '/-- %d pieces of %s_data (%s), lift %s, every label; NO JOIN here -/' % (len(pt), con, d['cert_id'], d['lift']), 'theorem kill : %s :=' % ' ∧ '.join('Fp %s' % lp(p['path']) for p in d['parts']), '  %s' % ('⟨%s⟩' % ', '.join(pt) if len(pt) > 1 else pt[0]), '', 'end ' + mod, '']
        nv, npair = sum(p['kind'] == 'v6' for p in d['parts']), sum(p['kind'] == 'pair' for p in d['parts']); tx = '\n'.join(['namespace ' + mod, OPEN.replace('MixTMKitsW192', WK[0]), ''] + out)
        for a, b in (('DSgn.FacPart.Lf', 'PHSZ.P1C.Mix.Lf3'), ('DSgn.FacPart.lchk', 'PHSZ.P1C.Mix.lchk3'), ('DSgn.FacPart.covB', 'PHSZ.P1C.Mix.covB3'), ('DSgn.FacPart.PartF', 'PHSZ.P1C.Mix.PartF3')): tx = tx.replace(a, b)
        assert not any(p['kind'] == 'dz' and int(d.get('deg') or 5) != 5 for p in d['parts']); return mod + '.kill', k5(d, tx), est, big, npc, nv, npair
    T, Tp = subt(full); Tp = re.sub(r'@(\d+)@', lambda m: term[int(m[1])], Tp); kits = 'K12 K7 K8 K4 %s K12_lok K7_lok %s_lok' % (KW, KW); form = OK.get((d['module'], d['cert'])); hcp = V7.E10.hcp(d) if form is None or d.get('claims') == ['tube'] else '(P2HB.KLS.partF %s)' % ('(%s.andL %s_ok)' % (d['ns'], con) if form == 'andL' else con + '_ok')
    if wide: hcp = 'cen_wok'
    idw = '(fun _ _ _ _ h => RCWID.inXOf_wide cen_wle h)' if wide else '(fun _ _ _ _ h => h)'
    nv, npair = sum(p['kind'] == 'v6' for p in d['parts']), sum(p['kind'] == 'pair' for p in d['parts'])
    out += ['theorem hT : P2HB.KLS.SubT.All %s (PHSZ.P1C.Mix.PartDS %s %s %s) := by' % (T, kits, par0, cst), '  simp only [P2HB.KLS.SubT.All]', '  exact %s' % Tp, '',
            '/-- **no end over the whole certificate box** of %s_data (%s), lift %s, every label, no hypothesis: %d pieces by version 6, %d by the pair leaf -/' % (con, d['cert_id'], d['lift'], nv, npair), 'theorem kill : RG.RestBoxKillAll (DQ1bBK.DFR.CellDF %s_data %s) :=' % (con, lf),
            '  PHSZ.P1C.Mix.kill_mix_ds %s_data %s rfl rfl %s MixTMS.rowsFM1_ok %s %s.2 %s %s %s %s hT' % (con, kits, WK[1], par0, q('nw'), hcp, idw, lf, T), '', 'end ' + mod, '']
    if hasdz:
        ndz = sum(p['kind'] in ('dz', 'mx', 'hz') for p in d['parts']); k = out.index('  simp only [P2HB.KLS.SubT.All]'); out[k - 1] = 'theorem hT : P2HB.KLS.SubT.All %s (fun path => SMK1.TJE.PartE SMK1.TJE.keDZ %s %s %s path ∨ PHSZ.P1C.Mix.PartDS %s %s %s path) := by' % (T, kz, par0, cst, kits, par0, cst)
        if hasmx: out[k - 1] = out[k - 1].replace(' path ∨ PHSZ.P1C.Mix.PartDS ', ' path ∨ ' + ''.join('SMK1.TJE.PartE %s %s %s %s path ∨ ' % (ke, kz, par0, cst) for ke in ('CFDF4.keDF', 'CFX23.keDM23', 'CFEL.keMix')) + 'PHSZ.P1C.Mix.PartDS ')
        elif hasfar: out[k - 1] = out[k - 1].replace(' path ∨ PHSZ.P1C.Mix.PartDS ', ' path ∨ SMK1.TJE.PartE CFDF4.keDF %s %s %s path ∨ %sPHSZ.P1C.Mix.PartDS ' % (kz, par0, cst, 'SMK1.TJE.PartE CFX23.keDM23 %s %s %s path ∨ ' % (kz, par0, cst) if has23 else ''))
        k = [n for n, x in enumerate(out) if x.startswith('  PHSZ.P1C.Mix.kill_mix_ds ')]; assert len(k) == 1; out[k[0] - 2] = out[k[0] - 2].replace(' by the pair leaf -/', ' by the pair leaf, %d by the direction leaf -/' % ndz)
        out[k[0]] = '  SMK1.TJE.kill_mix_dz_lit %s_data K12 K7 K8 K4 %s K5 K12_lok K7_lok %s_lok K5_lok rfl rfl rfl rfl %s MixTMS.rowsFM1_ok %s %s.2 %s %s %s %s cen_X cen_ok hT' % (con, KW, KW, WK[1], parC, q('nw'), hcp, idw, lf, T); npair += ndz
        if hasmx: out[k[0]] = out[k[0]].replace('SMK1.TJE.kill_mix_dz_lit', 'CFEL.kill_mix_all')
        elif hasfar: out[k[0]] = out[k[0]].replace('SMK1.TJE.kill_mix_dz_lit', 'CFX23.kill_mix_dzm23_lit' if has23 else 'CFDF4.kill_mix_dzf_lit')
        dg = int(d.get('deg') or 5); assert dg in (5, 7, 8), 'degree of the direction leaves'
        if dg != 5:
            for n, x in enumerate(out):
                if re.match(r'theorem (z\d+_|hT\b)|  (SMK1\.TJE|CFDG|CFDF4|CFX23)\.(partE_one|partDZ_of|partDF_one|partDF_of|partDM23_one|partDM23_of|kill_mix_dz_lit|kill_mix_dzf_lit|kill_mix_dzm23_lit)\b', x) or 'castE9 K7 K5' in x: out[n] = re.sub(r'(?<![\w.])K5(_lok)?(?!\w)', lambda m: 'K%d%s' % (dg, m[1] or ''), x)
    tx = '\n'.join(['namespace ' + mod, OPEN.replace('MixTMKitsW192', WK[0]), ''] + out)
    if hasdz or any(x.startswith('.ps ') for p in d['parts'] if p['kind'] == 'pair' for x in p['leaves']):
        for a, b in (('DSgn.FacPart.Lf', 'PHSZ.P1C.Mix.Lf3'), ('DSgn.FacPart.lchk', 'PHSZ.P1C.Mix.lchk3'), ('DSgn.FacPart.covB', 'PHSZ.P1C.Mix.covB3'), ('DSgn.FacPart.PartF', 'PHSZ.P1C.Mix.PartF3'), ('PHSZ.P1C.Mix.PartDS ', 'PHSZ.P1C.Mix.PartDS3 '), ('PHSZ.P1C.Mix.kill_mix_ds ', 'PHSZ.P1C.Mix.kill_mix_ds3 ')): tx = tx.replace(a, b)
        assert 'DSgn.FacPart' not in tx
    return mod + '.kill', k5(d, tx), est, big, npc, nv, npair

def main():
    FIRST, OUT, OKF, KIT = int(sys.argv[1]), sys.argv[2], sys.argv[3], sys.argv[4]; OK = {}
    for f in OKF.split(','):
        for ln in open(f):
            w = ln.split()
            if w[0] != 'MISSING': assert OK.get((w[0], w[1]), w[2]) == w[2], ('two forms', w); OK[(w[0], w[1])] = w[2]
    sha = {}
    for ln in gzip.open(KIT, 'rt'):
        w = ln.rstrip('\n').split('\t')
        if w[0].startswith('MixTMCensus'): sha[w[0]] = w[1]
    skip = set(); f = os.environ.get('VM_SKIP')
    if f: skip = {tuple(l.split()[:2]) for l in open(f) if l.strip()}
    D, seen = [], set()
    for f in sys.argv[5:]:
        for ln in opn(f):
            d = json.loads(ln); k = (d['cert_id'], d['lift'])
            if k in skip or k in seen: continue
            seen.add(k); assert d['covered'] == 1 or d['covered'] == '1', d['covered']; assert d['prefix_free'] is True and (PCS or sum(2.0 ** -len(p['path']) for p in d['parts']) == 1.0), ('cover', k); assert int(d['W']) in (160, 192) and d['chart'] == 'factored_mix1'; D.append((d, lift(d, '@PKG@', OK)))
    chunks, cur, cc = [], [], 0.0; HR, NL = 3600 * float(os.environ.get('VM_HOURS', '12')), int(os.environ.get('VM_LIFTS', '50'))
    for x in D:
        if cur and (cc + x[1][2] > HR or len(cur) >= NL): chunks.append(cur); cur, cc = [], 0.0
        cur.append(x); cc += x[1][2]
    if cur: chunks.append(cur)
    for n, c in enumerate(chunks): write(FIRST + n, OUT, c, sha)

def write(num, OUT, D, sha):
    PKG = '%s%03d' % (os.environ.get('VM_PREFIX', 'P1CVM'), num); COST, MAX = float(os.environ.get('VM_COST', '900')), int(os.environ.get('VM_MAX', '40')); o = os.path.join(OUT, PKG); os.makedirs(o); D = [(d, (x[0].replace('@PKG@', PKG), x[1].replace('@PKG@', PKG)) + x[2:]) for d, x in D]
    groups, cur, cc = [], [], 0.0
    for x in D:
        if cur and (cc + x[1][2] > COST or len(cur) >= MAX): groups.append(cur); cur, cc = [], 0.0
        cur.append(x); cc += x[1][2]
    if cur: groups.append(cur)
    man = open(o + '/man.tsv', 'x'); rf = open(o + '/ROWS_FORM.tsv', 'x'); man.write('\t'.join('cert_id lift cert_term census theorem module status parts n1 n0 secs'.split()) + '\n'); rf.write('\t'.join('module row_theorem row_form statement cert_id lift cert_term est_s'.split()) + '\n'); mods, sums = set(), []; tot = lng = 0.0; bigs = []
    for i, g in enumerate(groups):
        m = 'G%03d' % (i + 1); cs = sorted({d['module'] for d, _ in g}); np_ = sum(x[4] for _, x in g); e = sum(x[2] for _, x in g); tot += e; lng = max(lng, e); bigs.append(max(x[3] for _, x in g))
        tx = ['import P1SZ.MixAllDS3V1' if any('PartF3' in x[1] for _, x in g) else 'import P1SZ.MixAllDSV1'] + (['import SMJ.CenV1'] if any('SMK1.TJE.' in x[1] for _, x in g) else []) + (['import CFDG.GroupV1'] if any('CFDG.' in x[1] for _, x in g) else []) + (['import CFDF4.JoinV1'] if any('CFDF4.' in x[1] for _, x in g) else []) + (['import CFX23.JoinV2'] if any('CFX23.' in x[1] for _, x in g) else []) + (['import CFEL.FastM'] if any('CFEL.' in x[1] for _, x in g) else []) + (['import CFEM.FastM'] if any('CFEM.' in x[1] for _, x in g) else []) + (['import RCWID.WideV1'] if any('RCWID.' in x[1] for _, x in g) else []) + (['import SWXC.CentreV2'] if any('SWXC.V2.' in x[1] for _, x in g) else []) + (['import CS1BK1S.SplitV6'] if np_ else []) + [x for w, l in ((192, ['import MixTMKitLok192V1']), (160, ['import MixTMKitLok160V1', 'import SMK1.Wide160V1'])) if any(int(d['W']) == w for d, _ in g) for x in l] + ['import MixTMKitLokS128W512V1'] + ['import ' + c for c in cs] + ['', 'set_option autoImplicit false', 'set_option maxRecDepth 200000', 'set_option maxHeartbeats 0', '',
              '/-! %s.%s (vm_chunk_v7s.py = p1cls2h1h1b vm_chunk_v4.py + direction leaf pieces, smLight1; input 3): %d factored lifts, every label: version 6 pieces (smLight1, minkLb; %d long checks in pieces by closeSurf1b\'s CS1BK1S.SplitV6) and pair leaf pieces (deadSign1, e0rForm1), join PHSZ.P1C.Mix.kill_mix_ds. Standard axioms only. -/' % (PKG, m, len(g), np_), ''] + ([V7.E10.HDR % re.sub(r'[^A-Za-z0-9_]', '_', 'ckp_%s_%s' % (PKG, m)), ''] if any('ckproof%' in x[1] for _, x in g) else [])
        tx += [x[1] for _, x in g] + ['#print axioms %s' % x[0] for _, x in g] + ['']; b = '\n'.join(tx).encode(); fd = os.open('%s/%s.lean' % (o, m), os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644); os.write(fd, b); os.close(fd); sums.append((hashlib.sha256(b).hexdigest(), m + '.lean')); mods |= set(cs)
        for d, x in g:
            ct = '%s.%s_data' % (d['ns'], d['cert']); man.write('\t'.join(str(v) for v in (d['cert_id'], d['lift'], ct, d['module'], x[0], PKG + '.' + m, 'OK', len(d['parts']), '%d+%d' % (x[5], x[6]), 0, d.get('secs', '-'))) + '\n')
            rf.write('\t'.join(str(v) for v in (PKG + '.' + m, x[0], 'PIECES' if PCS else 'z', 'PIECES ONLY, NO KILL OF THE LIFT: paths ' + ' '.join(','.join('%d%s' % (a, '+' if h else '-') for a, h in p['path']) for p in d['parts'] if 'stub' not in p) if PCS else 'RG.RestBoxKillAll (DQ1bBK.DFR.CellDF %s %s)' % (ct, 'false' if d['lift'] == 'A' else 'true'), d['cert_id'], d['lift'], ct, round(x[2]))) + '\n')
    man.close(); rf.close()
    with open(o + '/CENSUS.tsv', 'x') as f: f.write('module\tsha256\n' + ''.join('%s\t%s\n' % (m, sha.get(m, 'UNKNOWN')) for m in sorted(mods)))
    with open(o + '/SOURCES.sha256', 'x') as f: f.write(''.join('%s  %s\n' % s for s in sums))
    print('# CHUNK %s lifts %d modules %d estimate_h %.2f longest_module_s %.0f largest_check_s %.0f pieces v6 %d pair %d census modules %d' % (PKG, len(D), len(groups), tot / 3600, lng, max(bigs), sum(x[5] for _, x in D), sum(x[6] for _, x in D), len(mods)))

    import datetime, subprocess
    sh = hashlib.sha256(open(o + '/SOURCES.sha256', 'rb').read()).hexdigest()[:16]
    print('\t'.join(str(v) for v in ('%s%03d' % (os.environ.get('VM_CHUNK', 'vM'), num), PKG, 'READY', len(groups), len(D), 'mixed factored (DQ1bBK.DFR.CellDF): version 6 + pair leaf', 'a maker order', '%.1f' % (tot / 3600), '%.0f' % lng, o, datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ'), sh)))

main()
