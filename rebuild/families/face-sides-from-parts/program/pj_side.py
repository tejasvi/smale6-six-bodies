"""one of the programs behind write_sides.py; README.md says what they do"""
import io, json, os, re, runpy, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
TREES, TB, SD, SEG, ROWS, OUT = sys.argv[1:7]
_s = open(os.path.join(HERE, 'gfpc1.py')).read().split('\ndef one(')[0]
sys.argv = ['gfpc1', 'parts', SEG, ROWS, OUT]
exec(compile(_s, 'gfpc1', 'exec'), globals())
from math import comb
import importlib.util
_p = importlib.util.spec_from_file_location('gfs6', os.path.join(HERE, 'gfs6.py'))
S6 = importlib.util.module_from_spec(_p)
_p.loader.exec_module(S6)
WDL = 256

def encw(dg, w):
    return sum((2 * abs(v) + (1 if v < 0 else 0)) << (w * n) for n, v in enumerate(dg))

def expand_i(cs, m, D):

    P = dict(cs)
    for a in range(3):
        M, e = m[a]
        if e == 0:
            continue
        R = {}
        for t, v in P.items():
            for b in range(t[a] + 1):
                u = list(t)
                u[a] = b
                u = tuple(u)
                R[u] = R.get(u, 0) + v * 2 ** (e * (D - t[a])) * comb(t[a], b) * M ** (t[a] - b)
        P = R
    return P

def part(tb, path, pol, O, rad0, rung=None):
    t0 = time.time()
    ch = O['chart']
    c = O['box']
    mm, h = sub_box(path)
    bi, cutm_ = [], []
    for b in range(3):
        cb, gb = c[2 * b], c[2 * b + 1]
        assert (gb * mm[b]) % TWO64 == 0 and (gb * h[b]) % TWO64 == 0, 'sub-box not exact on axis %d' % b
        bi += [cb + gb * mm[b] // TWO64, gb * h[b] // TWO64]
        e = 64 - (h[b].bit_length() - 1)
        assert h[b] == 1 << (64 - e) and mm[b] % h[b] == 0
        cutm_.append((mm[b] // h[b], e))
    D = max(max(t) for t in O['ts'])
    kk = D * sum(e for _, e in cutm_)
    D0q = [tuple(reexpand(O['cen'][j][q], O['ts'], mm, h) for q in (0, 1)) for j in range(6)]
    x = [complex(float(D0q[j][0].get((0, 0, 0), 0)), float(D0q[j][1].get((0, 0, 0), 0))) / U for j in range(6)]
    nofl = lambda cen: [0] * 12
    r, best = None, None
    for prm in ([tuple(int(v) for v in rung.split(','))] if rung else PR):
        k = ker(X.rows(ch), prm)
        r = KF.cellf(k, [bi[0] / U, bi[2] / U, bi[4] / U], [bi[1] / U, bi[3] / U, bi[5] / U], x, nofl, certout=True, facs=(1.3, 1.7, 1.15, 2.2), its=8, box_int=bi)
        if r['rc'] != 0:
            continue
        C = r['cert']
        ts8 = [tuple(t) for t in k.ts6]
        cen8 = [(int(C['cen_st'][j][0][0]), int(C['cen_st'][j][0][1])) for j in range(6)]
        rin8 = [int(v) for v in C['rinN']]

        dls, room = [], 9e9
        for p in (0, 1):
            for j in range(6):
                E = expand_i({t: v for t, v in zip(O['ts'], O['cen'][j][p]) if v}, cutm_, D)
                dg = dict(zip(ts8, X.dec(cen8[j][p], len(ts8))))
                assert set(E) <= set(dg), 'monomials'
                dl = [E.get(t, 0) - (dg[t] << kk) for t in ts8]
                l1 = sum(map(abs, dl))
                r0 = rad0[6 * p + j]
                room = min(room, 1 - (rin8[6 * p + j] + l1 / 2 ** kk) / r0)
                assert max(map(abs, dl)).bit_length() < WDL - 2
                dls.append(encw(dl, WDL))
        if room > 0:
            best = (prm, k, C, ts8, cen8, rin8, dls, room)
            break
    if best is None:
        return dict(tube=tb, path=path, state='NOCERT', why=(r or {}).get('why', '') or 'rc %s' % r['rc'], sec=round(time.time() - t0, 1))
    prm, k, C, ts8, cen8, rin8, dls, room = best
    keep = [i for i, t in enumerate(ts8) if sum(t) <= D0] if D0 else list(range(len(ts8)))
    cen, rn = [], list(rin8)
    for j in range(6):
        pr_ = []
        for p in (0, 1):
            dg = X.dec(cen8[j][p], len(ts8))
            rn[j + 6 * p] += sum(abs(dg[i]) for i in range(len(ts8)) if i not in set(keep))
            pr_.append(enc([dg[i] for i in keep]))
        cen.append(tuple(pr_))
    ts = [ts8[i] for i in keep]
    NM = 'PJ%sP%s' % (tb, path)
    for d_ in ('MC', 'JS'):
        os.makedirs(os.path.join(OUT, 'PJF', d_), exist_ok=True)
    tmp = os.path.join(OUT, 'PJF', 'JS', 'tmp_%s%s.cert.json' % (TB, SD))
    json.dump(C, open(tmp, 'w'), default=int)
    MEM = {}
    E4.write_new = lambda p_, t_, *a, **kw: MEM.__setitem__(str(p_), t_)
    av, so = sys.argv, sys.stdout
    sys.argv, sys.stdout = ['emit', tmp, ch, NM, '/MEM'], io.StringIO()
    try:
        runpy.run_path(PK + '/emit_lean1_v2dc.py', run_name='__main__')
    except SystemExit as e:
        if e.code not in (None, 0):
            raise RuntimeError('emit failed %s' % e.code)
    finally:
        sys.argv, sys.stdout = av, so
    imp, body = [], []
    for s in ('', 'K', 'R', 'T'):
        body.append('-- ==== %s%s ====' % (NM, s))
        for l in MEM['/MEM/%s%s.lean' % (NM, s)].splitlines():
            g = re.match(r'^import\s+(\S+)\s*$', l)
            if g:
                if not g.group(1).startswith('PK2.' + NM) and g.group(1) not in imp:
                    imp.append(g.group(1))
            elif not re.match(r'^set_option\s+(autoImplicit|maxRecDepth|maxHeartbeats)\b', l):
                body.append(l)
    mc = os.path.join(OUT, 'PJF', 'MC', '%sP%s.lean' % (tb, path))
    open(mc, 'w').write(''.join('import %s\n' % a for a in imp) +
                        'set_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option linter.all false\n'
                        '/-! # PJF.MC.%sP%s: sharp certificate %s without join floor on the part %s (dyadic) of the face tube %s, chart PK2.%s '
                        '(partJoin1 pj_side_v1.py; functions of bandBeb1 gen_face_pc_v1.py) -/\n' % (tb, path, prm, path, tb, ch) + '\n'.join(body) + '\n')
    E = tube(mc, NM)
    return dict(tube=tb, path=path, state='OK', chart=ch, prm=list(prm), kit=E['kit'], box=bi, m=cutm_, D=D, dls=dls, room=round(room, 4), rin=rin8, NM=NM,
                shrink=round(max(rin8) / max(O['rin']), 6), T8=tdt('T8', bi, ts8, cen8, rin8), pr8=lst(prl(ts8)), T=tdt('T', bi, ts, cen, rn), pr=lst(prl(ts)), sec=round(time.time() - t0, 1))

I_ = lambda v: '(%d)' % v
BX = lambda b: ' '.join(I_(v) for v in b)

def side(tb, sd, leaves):
    pol, box, O = face_tube('%s/%s.lean' % (SEG, tb))
    src = open('%s/%s.lean' % (SEG, tb)).read()
    rad0 = [int(v) for v in re.search(r'def radN : List ℕ := \[([^\]]*)\]', src).group(1).split(',')]
    ch, kit0 = O['chart'], O['kit0']
    P = []
    KS = [S6.code_of(te) for _, te, _ in leaves]
    assert all(k is not None for k in KS), 'leaf test %s' % [te for (_, te, _), k in zip(leaves, KS) if k is None][:3]
    FL = any(k >= 5 for k in KS)
    HV = FL or any(k in (3, 4) for k in KS)
    TT = '(10 ^ 4)' if HV else '0'
    LFN = 'FF1.leafHF' if FL else ('LHF.leafFH' if HV else 'LHF.leafFF')
    RFN = 'LHF.rfFH' if HV else 'LHF.rfFF'
    FSN = 'FF1.face_sideF' if FL else ('LHF.face_sideH' if HV else 'LHF.face_side')
    for pth, te, rg in leaves:
        k = S6.code_of(te)
        assert k is not None, 'leaf test %s' % te
        if k != 2:
            q = part(tb, pth, pol, O, rad0, rg)
        else:
            mm_, h_ = sub_box(pth)
            bo_ = []
            for b_ in range(3):
                cb_, gb_ = O['box'][2 * b_], O['box'][2 * b_ + 1]
                assert (gb_ * mm_[b_]) % TWO64 == 0 and (gb_ * h_[b_]) % TWO64 == 0, 'sub-box not exact'
                bo_ += [cb_ + gb_ * mm_[b_] // TWO64, gb_ * h_[b_] // TWO64]
            assert bo_[4] + bo_[5] <= 0, 'OUT leaf %s: x not <= 0 on the part' % pth
            q = dict(path=pth, state='OUT', box=bo_, room=None)
        q['code'] = k
        print(json.dumps({a: b for a, b in q.items() if a not in ('T8', 'T', 'pr8', 'pr', 'dls', 'rin')}), flush=True)
        if q['state'] == 'NOCERT':
            return dict(tube=tb, side=sd, state='NOCERT', path=pth)
        P.append(q)
    m = S6.RXCH.match(ch)
    cl = S6.CLS[m.group(1)]
    ex, e2 = S6.toks(m.group(2)), S6.toks(m.group(3)) if m.group(3) else [0] * 6
    PB, e = S6.plan_pb([(ex[j], e2[j]) for j in range(6)])
    face = re.match(r'^(C\d+F\d+[A-Z]*?)([TQ])(\d+)$', tb)
    bund = 'SMT.%s.%s%03d' % (face.group(1), 'B' if face.group(2) == 'T' else 'Q', int(face.group(3)) // 10)
    P0, CH, sb, W = 'PK2.' + tb, 'PK2.' + ch, 'true' if sd == 'B' else 'false', BX(O['box'])
    MOD = 'PJF.MS.%s%s' % (tb, sd)
    kn = lambda s: int(s[1:])
    GG = '(fun σ _ x => 0 < σ ∧ 0 < x)'
    ZS = lambda K, N, bx, rad: '(B3HT.zSideG (C1PD.canCls .%s) (B3HT.phi0 4 0) (B3HT.Ws EXp EXn E2p E2n) %s %s %s.wd %s.ts6 %s.tsY %s %s.cenSt %s.%s %s.body %s.outB %s)' % (cl, GG, K, N, N, N, bx, N, N, rad, CH, CH, sb)
    CI = '(R0SE.NonOwn.clsIdx (C1PD.canCls .%s))' % cl
    SDP = lambda bx: ('PJN.SdP ' + TT + ' %s (C1PD.canCls .%s) (B3HT.phi0 4 0) (B3HT.Ws EXp EXn E2p E2n) %s %s %s %s.wd %s.ts6 %s.tsY %s %s.cenSt %s.radN %s.body %s.outB %s') % (CI, cl, GG, sb, kit0, P0, P0, P0, W, P0, P0, CH, CH, bx)
    L = ['import PJN.SideV1', 'import %s' % bund, 'import LHF.FaceSideV1'] + (['import LHF.FaceSideV2'] if HV else []) + (['import FF1.FaceSideF1'] if FL else []) + ['import JSL2h3bSX.TruncV1', 'import BBK.RowFactV1', 'import BBK.R4.' + ch] + ['import PJF.MC.%sP%s' % (tb, q['path']) for q in P if q['state'] == 'OK']
    MASS = 'from the end mass 10^4 on' + (' (flipped pass)' if FL else '') if HV else 'every end mass'
    L += ['', 'set_option autoImplicit false', 'set_option linter.all false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', 'set_option profiler true', 'set_option profiler.threshold 300', '',
          '/-! # %s (partJoin1 pj_side_v1.py, 2026-12-23; input 3): side %s of the face tube `%s` (chart %s, class .%s, finished tube %s in %s) from %d certificates on parts of its box,' % (MOD, sd, tb, CH, cl, P0, bund, sum(q['state'] == 'OK' for q in P)),
          'joined by PJN.SideV1; %s. Standard axioms only. -/' % MASS, '', 'namespace %s' % MOD, '', 'open SXC MixHoTM.V0 MixTM5 MixTMS MixTMKitsW192 PK2', '',
          'def PB : List PI := [%s]' % ', '.join(PB), 'def e : List ℕ := ' + S6.lst(e), 'def EXp : List ℕ := ' + S6.lst([max(v, 0) for v in ex]), 'def EXn : List ℕ := ' + S6.lst([max(-v, 0) for v in ex]),
          'def E2p : List ℕ := ' + S6.lst([max(v, 0) for v in e2]), 'def E2n : List ℕ := ' + S6.lst([max(-v, 0) for v in e2]), 'theorem pb : pbOK true PB e EXp EXn E2p E2n = true := by decide +kernel',
          'theorem rf : %s .%s %s PB e = true := by decide +kernel' % (RFN, cl, sb), 'theorem hroot : posB rootB = true := by decide +kernel',
          'theorem chkT_lf {f : ℕ → Bx → Bool} {k : ℕ} {b : Bx} (hp : posB b = true) (h : f k b = true) : chkT f (.lf k) b = true := by', '  simp only [chkT, hp, h, Bool.and_self]', '',
          '/-- the finished tube -/', 'theorem T0 : EKSL.TC.TubeH %s %s.wd %s.ts6 %s.tsY %s %s.cenSt %s.radN %s.body %s.outB :=' % (kit0, P0, P0, P0, W, P0, P0, CH, CH),
          '  PJN.tubeH_of (pcs := %s.pcs) (parSt := %s.parSt) (lamSt := %s.lamSt) rfl rfl rfl (fun q => by obtain ⟨y, h1, h2, h3, -⟩ := %s.tube q; exact ⟨y, h1, h2, h3⟩)' % (P0, P0, P0, P0), '']
    for i, q in enumerate(P):
        if q['state'] == 'OUT':
            L += ['/-! ## part %d: %s, OUT (x <= 0 on the whole part) -/' % (i, q['path']), 'namespace P%d' % i, 'theorem done : %s :=' % SDP(BX(q['box'])),
                  '  PJN.sd_empty (fun u C t hb hG => absurd hG.2 (not_lt.mpr ((PJN.mem_iff.mp hb.2.2).2.trans (by norm_num))))',
                  '    (TOG1.EXT.leafCloseDXrG_of_restBoxKillAll (SEHV.TubeKill4.restKill_of_ratio (∅ : Set RG.BK) (fun b hb _ _ _ _ => absurd hb (Set.not_mem_empty b))))',
                  'end P%d' % i, '']
            continue
        if q['state'] != 'OK':
            raise ValueError('OUT part: not written yet')
        N, K, B, mm = 'PK2.' + q['NM'], q['kit'], BX(q['box']), '(%s)' % ', '.join('(%s, %d)' % (I_(M), e_) for M, e_ in q['m'])
        KP = max((kit0, K), key=kn)
        LF = '%s K6 P%d.T P%d.pr .%s %s PB e' % (LFN, i, i, cl, sb)
        L += ['/-! ## part %d: %s, certificate %s, largest inner radius %.2e of the finished tube\'s -/' % (i, q['path'], q['prm'], q['shrink']), 'namespace P%d' % i, q['T8'], 'def pr8 : List (ℕ × ℕ) := ' + q['pr8'], q['T'], 'def pr : List (ℕ × ℕ) := ' + q['pr'],
              'theorem td8 : tdOK %s T8 pr8 = true := by decide +kernel' % K, 'theorem td : tdOK %s T pr = true := by decide +kernel' % K, 'theorem tr : JSL2h3bSX.truncOK T8 T %d = true := by decide +kernel' % D0,
              'theorem data : C1XL.Ext.dataB 6 %s.parSt %s.body %s.body = true := by decide +kernel' % (N, CH, CH),
              'theorem box : C1XL.Ext.boxB %s %s %s = true := by decide +kernel' % (mm, W, B),
              'noncomputable def dls : List (List ℤ) := (%s : List ℕ).map fun p => (decFields %d %s.ts6 p).map Prod.snd' % (S6.lst(q['dls']), WDL, N),
              'theorem cut : C1XL.Ext.cutB %s %s %s %s %d %s.wd %s.ts6 %s.cenSt %s.radN 6 %s.wd %s.ts6 %s.cenSt %s.rinN dls = true := by decide +kernel' % (KP, kit0, K, mm, q['D'], P0, P0, P0, P0, N, N, N, N),
              'theorem pass : PJN.Pass %s %s.wd %s.ts6 %s.tsY %s %s.cenSt %s.radN %s.body %s.outB %s %s.wd %s.ts6 %s.tsY %s %s.cenSt %s.rinN :=' % (kit0, P0, P0, P0, W, P0, P0, CH, CH, K, N, N, N, B, N, N),
              '  PJN.pass_of %s_lok rfl (by decide) (by decide) (by decide) T0 %s_lok rfl (pcs := %s.pcs) (parSt := %s.parSt) (lamSt := %s.lamSt) (radN := %s.radN) rfl' % (kit0, K, N, N, N, N),
              '    (fun q => by obtain ⟨y, h1, h2, -⟩ := %s.tube q; exact ⟨y, h1, h2⟩) %s.loc data box %s_lok cut' % (N, N, KP),
              'theorem leaf : %s %d rootB = true := by decide +kernel' % (LF, q['code']),
              'theorem sideP : RLF1.LeafCloseDXrG %s %s %s :=' % (TT, ZS(K, N, B, 'rinN'), CI),
              '  %s .%s %s pb rf (by decide) (by decide) (by decide) (by decide)' % (FSN, cl, sb),
              '    (fun σ a x y hb hσ hz => BBK.XQS.hrow_of_fact4 .%s EXp EXn E2p E2n %s %s_lok rfl %s.wd %s.ts6 %s.tsY %s %s.body %s.outB (by decide) (by decide) (by decide) BBK.R4.%s.row4 hb hσ hz)' % (cl, K, K, N, N, N, B, CH, CH, ch),
              '    K6_lok rfl %s_lok rfl td ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩' % K,
              '    (fun s a x y hb hin hz => JSL2h3bSX.hyc_trunc %s_lok rfl td8 td tr _ y (PJN.hyc_self (wd := %s.wd) (ts6 := %s.ts6) (tsY := %s.tsY) (cenSt := %s.cenSt) (rinN := %s.rinN) rfl hin))' % (K, N, N, N, N, N),
              '    (chkT_lf (ct := .lf %d) hroot leaf)' % q['code'] if False else '    (ct := .lf %d) (chkT_lf hroot leaf)' % q['code'],
              'theorem done : %s := PJN.sd_part pass sideP' % SDP(B), 'end P%d' % i, '']
    lv = {q['path']: i for i, q in enumerate(P)}
    AX = {'s': 0, 'c': 1, 'x': 2}
    NN = [0]

    def go(pre, bx):
        if pre in lv:
            assert bx == P[lv[pre]]['box'], 'box of %s' % pre
            return 'P%d.done' % lv[pre]
        ext = {p[len(pre)] for p in lv if p.startswith(pre) and len(p) > len(pre)}
        assert len(ext) == 1, 'tree not binary at %r' % pre
        let = ext.pop()
        a = AX[let]
        c, h = bx[2 * a], bx[2 * a + 1]
        assert h % 2 == 0
        g = h // 2
        lo, hi = list(bx), list(bx)
        lo[2 * a], lo[2 * a + 1], hi[2 * a], hi[2 * a + 1] = c - g, g, c + g, g
        t1, t2 = go(pre + let + '0', lo), go(pre + let + '1', hi)
        nm = 'N%d' % NN[0]
        NN[0] += 1
        L.append('theorem %s : %s :=\n  PJN.sd_half_%s (by decide) (by decide) (by decide) %s %s   -- %s' % (nm, SDP(BX(bx)), 'uCt'[a], t1, t2, pre or '(whole box)'))
        return nm
    top = go('', list(O['box']))
    L += ['', '/-- **side %s of the face tube `%s` is closed for %s** -/' % (sd, tb, MASS if HV else 'every end mass'), 'theorem side%s : RLF1.LeafCloseDXrG %s %s %s := PJN.side_of %s' % (sd, TT, ZS(kit0, P0, W, 'radN'), CI, top), '', 'end %s' % MOD, '', '#print axioms %s.side%s' % (MOD, sd)]
    os.makedirs(os.path.join(OUT, 'PJF', 'MS'), exist_ok=True)
    open(os.path.join(OUT, 'PJF', 'MS', '%s%s.lean' % (tb, sd)), 'w').write('\n'.join(L) + '\n')
    json.dump([{a: b for a, b in q.items() if a not in ('T8', 'T', 'pr8', 'pr', 'dls', 'rin')} for q in P], open(os.path.join(OUT, 'PJF', 'JS', '%s%s.parts.json' % (tb, sd)), 'w'))
    return dict(tube=tb, side=sd, state='OK', T=('10000' if HV else 'every'), flipped=FL, module=MOD, parts=len(P), rooms=[q['room'] for q in P if q['state'] == 'OK'], mods=['PJF.MC.%sP%s' % (tb, q['path']) for q in P if q['state'] == 'OK'])

for l in open(TREES):
    r = json.loads(l)
    if r.get('tube') == TB and r.get('side') == SD and r.get('ok'):
        print(json.dumps(side(TB, SD, [(z[0], z[1], z[4] if len(z) > 4 and z[4] else None) for z in r['tree']])), flush=True)
        break
else:
    print(json.dumps(dict(tube=TB, side=SD, state='NOT IN TABLE')))
