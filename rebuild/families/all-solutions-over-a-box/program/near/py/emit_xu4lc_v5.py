import os as _os; _ROOT = _os.path.abspath(__file__).rsplit('/program/', 1)[0] + '/program'
import importlib.util
import json
import os
import subprocess
import sys
sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
H0 = _ROOT
P0 = H0 + '/near'
KD = H0 + '/fast/deliver'
for _p in (KD, H0 + '/taylor/fold/py/ext', H0 + '/cubic/kdag/py/p43c'):
    if _p not in sys.path:
        sys.path.append(_p)
sys.path.append(H0 + '/pair/deliver/two_tubes_v1/py')


def load(name, path):
    sp = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(sp)
    sp.loader.exec_module(m)
    return m


XL = load('emit_xu4l_v2_mod', P0 + '/py/emit_xu4l_v2.py')
LG = XL.LG
PR = load('pkl_rec_v1_mod', KD + '/pkl_rec_v1.py')
import light_rec_v3 as LRV
CERTS = json.load(open(os.environ['CERTMAP'])) if os.environ.get('CERTMAP') else {}
PAIRS = json.load(open(os.environ['PAIRMAP'])) if os.environ.get('PAIRMAP') else []
PMEM = {}
for _k, _f in enumerate(PAIRS):
    _J = json.load(open(_f))
    PMEM[_J['classP']] = (_f, 'P', _k)
    PMEM[_J['classM']] = (_f, 'M', _k)
KEYS = ['PNa', 'PNb', 'PNeP', 'PNeM', 'PNf']
NC = {'cert': 0, 'split': 0}
KILLS = {}


def num(x):
    return 'nat_lit 0x%x' % x if x > 1 << 60 else str(x)


def write_new(p, s):
    if os.path.exists(p):
        if open(p).read() != s:
            raise SystemExit('EXISTS with other content: ' + p)
        return
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'x') as f:
        f.write(s)


_prep = LG.prepare


def prepare_c(recs, tags, TR, ph, phix):
    li = [i for i, r in enumerate(recs) if '_certfile' not in r]
    bad = []
    for i in li:
        why = _prep([recs[i]], [tags[i]], TR, ph, phix)
        if why:
            bad.append('%s:%s:' % (recs[i]['key'], recs[i]['idx']))
    if bad:
        return 'light ALL ' + ' '.join(bad)
    PHD = dict(ph)
    for i, r in enumerate(recs):
        if '_certfile' not in r:
            continue
        if r.get('_pairfile'):
            C = json.load(open(r['_pairfile']))['mem'][r['_side']]
        else:
            C = json.load(open(r['_certfile']))
        DC, P, h, U = PR.cert_record(C)
        kd = TR['kinds'][r['key']]
        menu = LG.MENUS.get(r['key'], LG.MENU8)
        kc, why = LG.light_kill(DC, kd['kills'], menu[0], [PHD[phix[tags[i]]]], r['key'])
        if kc is None and why == 'kill':
            import split_fast_v1 as SF
            if r['key'] not in KILLS:
                KILLS[r['key']] = SF.Kills(kd['kills'])
            b_ = SF.best(DC, KILLS[r['key']])
            if b_ is not None and b_[3] < 0.985 and b_[0] in menu:
                kc = menu.index(b_[0])
                r['_split'] = (b_[0], b_[1], b_[2], b_[3])
        if kc is None:
            return 'certificate %s:%s:%s' % (r['key'], r['idx'], why)
        rect = LG.slots_ok(DC, PR.rects(DC))
        r['_kc'] = kc
        r['rect'] = rect
        r['_cert'] = {'P': P, 'h': h, 'U': U, 'b': LRV.pack_rect(rect), 'C': C, 'C_DC': DC}
        r['_pack'] = (P, h, None)
    return None


LG.prepare = prepare_c


def write_c(mod, outdir, recs, tags, SK, ph, CF, tie, box, batch=24):
    lm, hm = CF['lightkeys'], CF['heavykeys']
    K, m = len(recs), CF['m']
    HDL = LG.HDL
    cid = mod.split('.')[-1]
    base = os.path.join(outdir, *mod.split('.'))
    os.makedirs(base, exist_ok=True)
    cert = [i for i in range(K) if '_cert' in recs[i]]
    NC['cert'] = len(cert)
    kcs, PH = [], {}
    for i, r in enumerate(recs):
        kcs.append(r['_kc'])
        if i not in cert:
            p = r['_pack']
            PH.setdefault((p[0], p[1]), len(PH))
    cmod = {}
    for a in sorted(set(tags[i] for i in cert if not recs[i].get('_pairfile'))):
        key = KEYS[a]
        ii = [i for i in cert if tags[i] == a and not recs[i].get('_pairfile')]
        files = [recs[i]['_certfile'] for i in ii]
        mname = '%s_%s' % (cid, key)
        subprocess.run([sys.executable, '-I', KD + '/pkl_emit_v2.py', outdir, 'NPAPMC1C', 'Ch' + key, mname] + files, check=True, stdout=subprocess.DEVNULL)
        for j, i in enumerate(ii):
            cmod[i] = ('NPAPMC1C.' + mname, j)
        rows = 'NPAPMC1C.Rows' + key
        write_new(os.path.join(outdir, 'NPAPMC1C', 'Rows%s.lean' % key), '\n'.join([
            'import NPAPK.ProgCEV1', 'import KT4B.UpV1', 'import NPAPMC1C.Ch' + key, 'import ' + lm, '',
            'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '',
            '/-! # %s (npaPMCorner1 emit_xu4lc_v1): the chart NPAPMC1C.Ch%s (pkl_emit_v2, rows of gen_NR_PM_K.json kind %s) has the rows of the light key %s.k%d -/' % (rows, key, key, lm, a), '',
            'namespace ' + rows, '',
            'theorem rows : NPAPK.rowsOK 7 NPAPMC1C.Ch%s.body NPAPMC1C.Ch%s.outB ((List.range 7).map (fun r => KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) %s.k%d.F r))) = true := by decide +kernel' % (key, key, lm, a),
            '', 'end ' + rows, '']))
    files = {}
    U = ['import KT4L.Defs', '', HDL, '/-! # %s.LU (npaRL1 npa_light_v3, npaPMCorner1 emit_xu4lc_v1): parameter boxes and disc test expressions of the piece -/' % mod, '', 'namespace %s' % mod, 'open KT4L', '']
    for (P, h), j in PH.items():
        U += ['noncomputable def bP%d : Nat := %s' % (j, LG.num(P)), 'noncomputable def bh%d : Nat := %s' % (j, LG.num(h))]
    U += ['noncomputable def %s : LE := %s' % (n, LG.le(LG.tup(e))) for n, e in ph] + ['', 'end %s' % mod, '']
    files['LU'] = '\n'.join(U)
    nb = (K + batch - 1) // batch
    for b in range(nb):
        L = ['import KT4X.CokL', 'import %s' % lm, 'import %s.LU' % mod, '', HDL, '/-! # %s.L%d (npaRL1 npa_light_v3, npaPMCorner1 emit_xu4lc_v1): light records -/' % (mod, b), '', 'namespace %s' % mod, 'open KT4L', '']
        for i in range(b * batch, min(K, (b + 1) * batch)):
            a = tags[i]
            if i in cert:
                L += ['/-- %s %s: record from a whole-box certificate in %s.R%03d (this entry is not used) -/' % (recs[i]['key'], recs[i]['idx'], mod, i),
                      'noncomputable def r%03d : KT4X.CRec := ⟨0, 0, 0⟩' % i, '']
                continue
            p = recs[i]['_pack']
            j = PH[(p[0], p[1])]
            L += ['/-- %s %s -/' % (recs[i]['key'], recs[i]['idx']), 'noncomputable def r%03d : KT4X.CRec := ⟨bP%d, bh%d, %s⟩' % (i, j, j, LG.num(p[2])),
                  'theorem ok%03d : KT4X.cA2 %s.k%d r%03d [KT4X.kill %s.k%d %d, %s] = true := by decide +kernel' % (i, lm, a, i, lm, a, kcs[i], CF['phix'][a]), '']
        files['L%d' % b] = '\n'.join(L + ['end %s' % mod, ''])
    PRM = {}
    for k in sorted(set(recs[i]['_pairno'] for i in cert if recs[i].get('_pairfile'))):
        pf = next(recs[i]['_pairfile'] for i in cert if recs[i].get('_pairno') == k)
        J = json.load(open(pf))
        C2 = J['cert']
        cfile = os.path.join(base, 'paircert_%d.json' % k)
        json.dump(C2, open(cfile, 'w'))
        pname = '%s_PR%d' % (cid, k)
        subprocess.run([sys.executable, '-I', KD + '/pkl_emit_v2.py', outdir, 'NPAPMC1C', 'ChPairPNb', pname, cfile], check=True, stdout=subprocess.DEVNULL)
        with open(os.path.join(outdir, 'NPAPMC1C', pname + 'H.lean'), 'w') as f:
            f.write('import NPAPMC1C.%s\n\n/-! # NPAPMC1C.%sH: not used (npaPMCorner1 emit_xu4lc_v5): the tube of this pair certificate is proved in NPAPMC1C.%sTH with the kits of NPNP.KitsV1 -/\n' % (pname, pname, pname))
        PRM[k] = ('NPAPMC1C.' + pname, J)
        key = '%s.k1' % lm
        write_new(os.path.join(outdir, 'NPAPMC1C', 'RowsPairPNb.lean'), '\n'.join([
            'import NPNP.CvPV1', 'import NPAPMC1C.ChPairPNb', 'import %s' % lm, '', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '',
            'namespace NPAPMC1C.RowsPairPNb', '',
            '/-- the program of the pair certificates is the twelve pinned pair rows of the light key PNb (once per kind) -/',
            'theorem rows : NPAPK.rowsOK 12 NPAPMC1C.ChPairPNb.body NPAPMC1C.ChPairPNb.outB (NPNP.cvRows (NPNP.rowK %s)) = true := by decide +kernel' % key,
            'theorem pin : NPNP.pinOK (NPNP.rowK %s) = true := by decide +kernel' % key, '', 'end NPAPMC1C.RowsPairPNb', '']))
        import plib_v1 as PBL
        T2 = J['two']
        DG = T2['DG']
        gmap = {tuple(m): v for m, v in T2['g']}
        hx = lambda v: 'nat_lit 0x%x' % v if v > 1 << 60 else str(v)
        prr = lambda p: '(%s, %s)' % (hx(p[0]), hx(p[1]))
        msg = PBL.monos(DG)
        gS = (PBL.enc([gmap[tuple(m)][0] for m in msg], C2['wd']), PBL.enc([gmap[tuple(m)][1] for m in msg], C2['wd']))
        cc2 = 'NPAPMC1C.%s.C0.' % pname
        qT = 'NPAPMC1C.%sT' % pname
        KR2 = 'K%d' % C2['LR']
        LT = ['import NPNP.TwoL', 'import NPAPMC1C.%s' % pname, '', HDL, 'namespace %s' % qT, 'open MixTM5 MixTMKitsW192', '',
              'noncomputable def T : NPNP.TD := ⟨%d, %s, %d, %d, %d, %d, %d⟩' % (DG, prr(gS), T2['ab'][0], T2['ab'][1], T2['M0'], T2['gam'], T2['eps'])]
        for side in ('P', 'M'):
            C7 = J['mem'][side]
            LT += ['noncomputable def st%s : List (List (Nat × Nat)) := [%s]' % (side, ', '.join('[%s]' % prr(st[0]) for st in C7['cen_st'])),
                   'noncomputable def rd%s : List Nat := [%s]' % (side, ', '.join(hx(v) for v in C7['rinN']))]
        LT += ['theorem fm : NPNP.formN 12 %sparSt %scenSt = true := by decide +kernel' % (cc2, cc2),
               'theorem two : NPNP.two12 %d %d %scenSt %srinN T stP stM rdP rdM = true := by decide +kernel' % (C2['DC'], C2['wd'], cc2, cc2), '']
        for side in ('P', 'M'):
            DCm, Pm, hm_, Um = PR.cert_record(J['mem'][side])
            LT += ['noncomputable def r%s : KT4L.Rec := ⟨nat_lit 0x%x, nat_lit 0x%x, [%s], []⟩' % (side, Pm, hm_, ', '.join('nat_lit 0x%x' % u for u in Um)),
                   'theorem cv%s : PKL.convOK %s %d %d %spcs (List.replicate 7 []) st%s rd%s r%s = true := by decide +kernel' % (side, KR2, C2['DC'], C2['wd'], cc2, side, side, side), '']
        files_pair = {qT: '\n'.join(LT + ['end %s' % qT, ''])}
        kfx = lambda n: ('NPNP.kitF_K%d' if n in (3, 4) else 'PKL.Fast.kitF_K%d') % n
        KRn, KMn = C2['LR'], C2['LM']
        dd = '(monos %d) (monos %d)' % (C2['DC'], C2['DY'])
        bo, oo = 'NPAPMC1C.ChPairPNb.body', 'NPAPMC1C.ChPairPNb.outB'
        te = 'PK2.tenv1 K%d %d %s %spcs %sparSt %slamSt 12 u' % (KRn, C2['wd'], dd, cc2, cc2, cc2)
        sy = 'progSys (12 + 3) 12 (PK2.buildProg1 12 %s) (PK2.buildOut1 12 %s) (PK2.parV2 K%d %d %s %spcs %sparSt %slamSt u)' % (bo, oo, KRn, C2['wd'], dd, cc2, cc2, cc2)
        qE = 'NPAPMC1C.%sTH' % pname
        files_pair[qE] = ('import NPNP.Pair12V1\nimport NPNP.KitsV1\nimport PKL.CertFS\nimport MixTMKitLok192V1\nimport NPAPMC1C.ChPairPNbH\nimport NPAPMC1C.ChPairPNbJ_ok\n'
                          'import NPAPMC1C.RowsPairPNb\nimport %s\n\nset_option autoImplicit false\nset_option linter.all false\nset_option maxRecDepth 1000000\n\nnamespace %s\n'
                          'open MixTM5 MixTMS MixTMKitsW192 MixHoTM.Sem MixHoTM.KG MixHoTM.Chk\n\n' % (qT, qE) +
                          'theorem htube : ∀ u : ℕ → ℝ, ∃ y : ℕ → ℂ,\n    (∀ i < 12, PK2.chartRow 12 %s %s (PK2.Xv1 12 (%s y)) (%s y) i = 0) ∧\n'
                          '    (∀ a < 2 * 12, |zr (%s) y a - zr (%s) (PK2.cenV K%d %d (monos %d) %scenSt u) a| ≤ (%srinN.getD a 0 : ℝ) / 2 ^ K%d.S) :=\n' % (bo, oo, te, te, sy, sy, KRn, C2['wd'], C2['DC'], cc2, cc2, KRn) +
                          '  PKL.cert_htube K%d_lok K%d_lok rfl rfl NPAPMC1C.ChPairPNbH.hwf NPAPMC1C.ChPairPNbH.hout (PKL.Fast.certOK_of_F %s %s NPAPMC1C.ChPairPNbJ.cse %sok)\n\n' % (KRn, KMn, kfx(KRn), kfx(KMn), cc2) +
                          '/-- **both zeros of the pair box have their enclosure statement** -/\ntheorem ex : PKL.EncS %s %s.rP ∧ PKL.EncS %s %s.rM :=\n'
                          '  NPNP.encS_pair12 %s K%d_lok rfl NPAPMC1C.RowsPairPNb.rows NPAPMC1C.RowsPairPNb.pin htube %s.fm %s.two %s.cvP %s.cvM\n\nend %s\n\n#print axioms %s.ex\n' % (
                              key, qT, key, qT, key, KRn, qT, qT, qT, qT, qE, qE))
        for mn, txt in files_pair.items():
            pth = os.path.join(outdir, *mn.split('.')) + '.lean'
            os.makedirs(os.path.dirname(pth), exist_ok=True)
            with open(pth, 'w') as f:
                f.write(txt)
    for i in cert:
        r, a = recs[i], tags[i]
        c = r['_cert']
        C = c['C']
        q = '%s.R%03d' % (mod, i)
        if r.get('_pairfile'):
            pmod = PRM[r['_pairno']][0]
            sd = r['_side']
            files['R%03d' % i] = None
            sp = r.get('_split')
            if sp:
                import split_kill_v1 as SKL
                NC['split'] += 1
                ptxt = SKL.text(c['C_DC'], sp[1], 'p')
                tsl = ['theorem tsK : KT4S.tstS %s.k%d r (KT4X.kill %s.k%d %d) p b = true := by decide +kernel' % (lm, a, lm, a, kcs[i]),
                       'theorem tsD : PKL.tstA %s.k%d r [%s.%s] b = true := by decide +kernel' % (lm, a, mod, CF['phix'][a])]
            else:
                ptxt = ''
                tsl = ['theorem ts : PKL.tstA %s.k%d r [KT4X.kill %s.k%d %d, %s.%s] b = true := by decide +kernel' % (lm, a, lm, a, kcs[i], mod, CF['phix'][a])]
            files['R%03d' % i] = '\n'.join(['import PKL.RecL'] + (['import KT4S.SplitL'] if sp else []) + ['import %s' % lm, 'import %s.LU' % mod, 'import %sT' % pmod, '', HDL,
                '/-! # %s (npaPMCorner1 emit_xu4lc_v4): the record of %s %s (key PNb) from the pair box %s, member %s (npaNearPair1 two_tubes) -/' % (q, r.get('_origkey', r['key']), r['idx'], pmod, sd), '',
                'namespace %s' % q, '', 'noncomputable def r : KT4L.Rec := %sT.r%s' % (pmod, sd), 'noncomputable def b : Nat := nat_lit 0x%x' % c['b'], ''] + ([ptxt] if ptxt else []) + tsl + ['', 'end %s' % q, ''])
            files['R%03dH' % i] = '\n'.join(['import PKL.RecX', 'import %sTH' % pmod, 'import %s' % q, '', 'set_option autoImplicit false', 'set_option linter.all false', '',
                'namespace %sH' % q, '', 'theorem ex : PKL.EncS %s.k%d %s.r := (%sTH.ex).%d' % (lm, a, q, pmod, 1 if sd == 'P' else 2), '', 'end %sH' % q, '', '#print axioms %sH.ex' % q, ''])
            continue
        cm, j = cmod[i]
        KR = 'K%d' % C['LR']
        cc = '%s.C%d.' % (cm, j)
        sp = r.get('_split')
        if sp:
            import split_kill_v1 as SKL
            NC['split'] += 1
            ptxt = SKL.text(c['C_DC'], sp[1], 'p')
            tsl = ['theorem tsK : KT4S.tstS %s.k%d r (KT4X.kill %s.k%d %d) p b = true := by decide +kernel' % (lm, a, lm, a, kcs[i]),
                   'theorem tsD : PKL.tstA %s.k%d r [%s.%s] b = true := by decide +kernel' % (lm, a, mod, CF['phix'][a])]
        else:
            ptxt = ''
            tsl = ['theorem ts : PKL.tstA %s.k%d r [KT4X.kill %s.k%d %d, %s.%s] b = true := by decide +kernel' % (lm, a, lm, a, kcs[i], mod, CF['phix'][a])]
        files['R%03d' % i] = '\n'.join([
            'import PKL.RecL'] + (['import KT4S.SplitL'] if sp else []) + ['import %s' % lm, 'import %s.LU' % mod, 'import %s' % cm, '', HDL,
            '/-! # %s (npaPMCorner1 emit_xu4lc_v1): the record of %s %s made from its whole-box certificate %s.C%d (kt4Fast1 pkl_rec_v1.cert_record) -/' % (q, r['key'], r['idx'], cm, j), '',
            'namespace %s' % q, 'open MixTM5 MixTMKitsW192', '',
            'noncomputable def r : KT4L.Rec := ⟨nat_lit 0x%x, nat_lit 0x%x, [%s], []⟩' % (c['P'], c['h'], ',\n  '.join('nat_lit 0x%x' % u for u in c['U'])),
            'noncomputable def b : Nat := nat_lit 0x%x' % c['b'], ''] + ([ptxt] if ptxt else []) + [
            'theorem cv : PKL.convOK %s %d %d %spcs %sparSt %scenSt %srinN r = true := by decide +kernel' % (KR, C['DC'], C['wd'], cc, cc, cc, cc)] + tsl + ['',
            'end %s' % q, ''])
        files['R%03dH' % i] = '\n'.join([
            'import PKL.RecX', 'import %sH' % cm, 'import NPAPMC1C.Rows%s' % KEYS[a], 'import %s' % q, '',
            'set_option autoImplicit false', 'set_option linter.all false', 'set_option maxRecDepth 1000000', '',
            'namespace %sH' % q, 'open MixTM5 MixTMS MixTMKitsW192', '',
            '/-- the enclosure statement of the record -/',
            'theorem ex : PKL.EncS %s.k%d %s.r := PKL.exS_of_cert %s.k%d %s.r %s_lok NPAPMC1C.Rows%s.rows %sH.htube%d %s.cv' % (lm, a, q, lm, a, q, KR, KEYS[a], cm, j, q), '',
            'end %sH' % q, '', '#print axioms %sH.ex' % q, ''])
    ql = CF['qlean']
    W6, W5 = ' '.join(ql(x) for x in box), ' '.join(ql(x) for x in box[1:])
    kf = CF['kf']
    Pc = ['import %s' % hm, 'import %s' % CF['ctor_mod'], 'import NPAPMC1.CertJoinV2'] + (['import KT4S.SplitPKL'] if any(recs[i].get('_split') for i in cert) else []) + ['import %s.UD' % mod] + ['import %s.L%d' % (mod, b) for b in range(nb)] + \
         ['import %s.R%03dH' % (mod, i) for i in cert] + ['', 'set_option linter.all false', HDL,
         '/-! # %s.Piece (npaRL1 npa_light_v3, npaPMCorner1 emit_xu4lc_v1): the %s piece from light records and %d certificate records over w [%s, %s], q [%s, %s], t [%s, %s] -/' % ((mod, CF['label'], len(cert)) + tuple(box)), '', 'namespace %s' % mod, '', CF['open'], 'open KT4B (toCE toD)',
         'open NPASUB NPASUB.SC', '', 'noncomputable section', '',
         'def RcL : List KT4X.CRec := [%s]' % ', '.join('r%03d' % i for i in range(K)),
         'def tagL : List (Fin %d) := [%s]' % (m, ', '.join(map(str, tags))), 'def kcL : List Nat := [%s]' % ', '.join(map(str, kcs)),
         'def onL : List (List Bool) := [%s]' % ', '.join('[%s]' % ', '.join('true' if c in SK.get(a, ()) else 'false' for c in range(7)) for a in range(m)),
         'def recN (n : Nat) : KT4L.Rec := match n with'] + ['  | %d => %s.R%03d.r' % (i, mod, i) for i in cert] + ['  | _ => KT4X.ofC (RcL.getD n r000)',
         'def rcN (n : Nat) : Nat := match n with'] + ['  | %d => %s.R%03d.b' % (i, mod, i) for i in cert] + ['  | _ => KT4X.rcC (RcL.getD n r000)',
         'def rec (i : Fin %d) : KT4L.Rec := recN i.val' % K, 'def rcF (i : Fin %d) : Nat := rcN i.val' % K, 'def tag (i : Fin %d) : Fin %d := tagL.getD i.val 0' % (K, m), 'def kcN (i : Fin %d) : Nat := kcL.getD i.val 0' % K,
         'def phL (a : Fin %d) : KT4L.LE := match a with' % m] + ['  | ⟨%d, _⟩ => %s' % (a, CF['phix'][a]) for a in range(m)] + ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % m,
         'def es (i : Fin %d) : List KT4L.LE := [KT4X.kill (%s.KL (tag i)) (kcN i), phL (tag i)]' % (K, hm), 'def on (a : Fin %d) : Nat → Bool := fun c => (onL.getD a.val []).getD c false' % m,
         'def T (i : Fin %d) : KDataT := twin (toD (%s.KL (tag i)) (rec i))' % (K, hm), 'def Qs (i : Fin %d) : Nat → CE := QsC (toD (%s.KL (tag i)) (rec i))' % (K, hm),
         'def cenT (i : Fin %d) : Nat → Int := (toD (%s.KL (tag i)) (rec i)).pc' % (K, hm), 'def widT (i : Fin %d) : Nat → Int := (toD (%s.KL (tag i)) (rec i)).h' % (K, hm),
         'def kc (i : Fin %d) : NPRL1.CUT.KTree := NPRL1.CUT.KTree.leaf (kcN i)' % K, 'def R (i : Fin %d) : NPTL1.PT2.RectZ := NPRL1.LGT.rectOf (on (tag i)) (rcF i)' % K, '',
         'theorem encAll : ∀ i : Fin %d, NPAPMC1.CJ2.Enc (%s.KL (tag i)) (rec i) := fun i => match i with' % (K, hm)] + [
         ('  | ⟨%d, _⟩ => NPAPMC1.CJ2.enc_cert %s.R%03dH.ex' % (i, mod, i)) if i in cert else ('  | ⟨%d, _⟩ => NPAPMC1.CJ2.enc_light (KT4Y.cA2_facts %s.ok%d ok%03d)' % (i, lm, tags[i], i))
         for i in range(K)] + ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
         'theorem tstAll : ∀ i : Fin %d, PKL.Tst (%s.KL (tag i)) (rec i) (es i) (rcF i) := fun i => match i with' % (K, hm)] + [
         (('  | ⟨%d, _⟩ => NPAPMC1.CJ2.tst_pair (KT4S.tstS_facts %s.R%03d.tsK) (PKL.tstA_facts %s.R%03d.tsD)' % (i, mod, i, mod, i)) if recs[i].get('_split') else ('  | ⟨%d, _⟩ => PKL.tstA_facts %s.R%03d.ts' % (i, mod, i))) if i in cert else ('  | ⟨%d, _⟩ => NPAPMC1.CJ2.tst_of_facts (KT4Y.cA2_facts %s.ok%d ok%03d)' % (i, lm, tags[i], i))
         for i in range(K)] + ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
         'theorem kcLt : ∀ i : Fin %d, kcN i < %s := by decide +kernel' % (K, ('%s.nk (tag i)' % hm) if CF.get('nk') else len(LG.MENU8)), '',
         ] + [x for a in range(m) for x in ('theorem phEq%d : toCE (phL ⟨%d, by decide⟩) = %s :=' % (a, a, CF['phlean'].replace(' a)', ' ⟨%d, by decide⟩)' % a)), '  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)')] + ['',
         'theorem phEq : ∀ a : Fin %d, toCE (phL a) = %s := fun a => match a with' % (m, CF['phlean'])] + ['  | ⟨%d, _⟩ => phEq%d' % (a, a) for a in range(m)] + ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % m, '',
         'theorem okAll : ∀ i : Fin %d, NPRL1.CUT.RecOK4NGT certAny (%s (tag i)) 3 (Qs i) (cenT i) (widT i) (kc i) (T i) := fun i =>' % (K, kf),
         '  NPAPMC1.CJ2.recOK_any (%s (tag i)) (%s.keyAll (tag i)) (encAll i) (tstAll i) (kcN i) _ (List.mem_cons_self) (%s.killAll (tag i) (kcN i) (kcLt i))' % (kf, hm, hm), '',
         'theorem cPhAll : ∀ i : Fin %d, certAny.pos (T i) (CHTail.GK.csubst (NPTL1.PT2.shF 3 7 3 (Qs i)) (%s)) = true := fun i =>' % (K, CF['phlean'].replace(' a)', ' (tag i))')),
         '  NPAPMC1.CJ2.posOfT (tstAll i) (phL (tag i)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag i))', '',
         'theorem cRAll : ∀ i : Fin %d, NPTL1.PT2.rectOK certAny (T i) (NPTL1.PT2.shF (%s (tag i)).k (%s (tag i)).kd.n 3 (Qs i)) (%s (tag i)).k (%s (tag i)).kd.n (R i) = true := fun i =>' % ((K,) + (kf,) * 4),
         '  NPAPMC1.CJ2.rectOKKT (%s (tag i)) (%s.keyAll (tag i)) (tstAll i) (on (tag i))' % (kf, hm), '',
         'theorem hqTAll : ∀ i : Fin %d, NPTL1.PT.qchkK 3 (cenT i) (widT i) (%s (tag i)) (%s (tag i)) = true := by decide +kernel' % (K, CF.get('LKtext') or CF['LK'] + ' ' + W6, CF.get('HKtext') or CF['HK'] + ' ' + W5), '',
         'def Rj (i : Nat) : NPTL1.PT2.RectZ := NPRL1.LGT.rectOf (on (tagL.getD i 0)) (rcN i)'] + tie['text'] + ['',
         'theorem pairsOK : pairsB %d check = true := by decide +kernel' % K, ''] + CF['piece'](K, W6, tie) + ['', 'end', '', 'end %s' % mod, '', '#print axioms %s.piece' % mod, '']
    files['Piece'] = '\n'.join(Pc).replace('\ndef ', '\nnoncomputable def ')
    for n, t in files.items():
        with open(os.path.join(base, n + '.lean'), 'w') as f:
            f.write(t)
    return {'light': 'OK', 'modules': ['%s.LU' % mod, '%s.UD' % mod] + ['%s.L%d' % (mod, b) for b in range(nb)] + ['%s.R%03d' % (mod, i) for i in cert] +
            ['%s.R%03dH' % (mod, i) for i in cert] + ['%s.Piece' % mod], 'kills': kcs, 'cert': [[recs[i]['key'], recs[i]['idx'], i] for i in cert]}


XL._write = write_c

if __name__ == '__main__':
    args = sys.argv[1:]
    recdir = os.path.join(args[7], '..', 'recs_c')
    os.makedirs(recdir, exist_ok=True)
    seen, nf = set(), []
    for f in args[11:]:
        out = os.path.join(recdir, os.path.basename(f))
        with open(out, 'w') as o:
            for ln in open(f):
                if not ln.strip():
                    continue
                r = json.loads(ln)
                kx = '%s%d' % (r['key'], int(r['idx']))
                if kx in PMEM:
                    pf, side, pk = PMEM[kx]
                    r = {'key': 'PNb', 'idx': r['idx'], 'good': True, '_certfile': pf, '_pairfile': pf, '_side': side, '_pairno': pk, '_origkey': r['key']}
                    seen.add(kx)
                elif kx in CERTS:
                    r = {'key': r['key'], 'idx': r['idx'], 'good': True, '_certfile': CERTS[kx]}
                    seen.add(kx)
                o.write(json.dumps(r) + '\n')
        nf.append(out)
    miss = sorted((set(CERTS) | set(PMEM)) - seen)
    assert not miss, ('certificate classes without a record line', miss)
    XL.X.set_window(args[1], args[2])
    V = load('v10', H0 + '/light/py/npa_kt4_emit_pm_v10.py')
    V.CANON, V.RECT2, V.U4M, V.PM2, V.PM3, V.CUTT, V.LIGHT = True, True, True, True, True, True, True
    XL.X.patch(V)
    _u4 = V.u4_full
    _pos = V.posT4
    MARK = {'pseudo': True}
    V.posT4 = lambda D, e: (True, None) if D is MARK else _pos(D, e)

    def u4_wrap(recs, *a):
        lr = [r for r in recs if '_certfile' not in r]
        if not any(r['key'] == 'PNb' for r in lr):
            c = next(r for r in recs if r['key'] == 'PNb')
            Jc = json.load(open(c['_certfile']))
            DCc = PR.cert_record(Jc['mem'][c['_side']] if c.get('_pairfile') else Jc)[0]
            lr = [{'key': 'PNb', 'idx': -1, 'D': {'cR': [DCc['cR'][0]], 'cI': [DCc['cI'][0]], 'pc': list(DCc['pc'])}, 'Q': [('cst', 0, 0)] * 7, 'D4': MARK}] + lr
        return _u4(lr, *a)
    V.u4_full = u4_wrap
    V.mode_emit(args[:11] + nf)
    NH = XL.NH
    assert NH.get('ctor') == 1 and NH.get('xargs') == 1 and NH.get('pairX3') == 1 and NH.get('ties') == 1, ('xu4l rewrites', NH)
    pth = os.path.join(args[7], *args[8].split('.'), 'Piece.lean')
    t = open(pth).read()
    if 'import KT4Y.CokL2' not in t:
        open(pth + '.part', 'w').write('import KT4Y.CokL2\n' + t)
        os.replace(pth + '.part', pth)
    print('XU4L LAYER rewrites', NH, 'window', XL.X.XA, XL.X.XD, 'pairs by extra tests', XL.X.NRAT, flush=True)
    print('XU4LC LAYER certificate classes %d of %s, kill on parts %d, pair members %d' % (NC['cert'], len(CERTS) + len(PMEM), NC['split'], len(PMEM)), flush=True)
