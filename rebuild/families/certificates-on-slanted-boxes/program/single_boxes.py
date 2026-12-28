"""The Lean text of SINGLE certificates over slanted boxes. cert(record) repeats the whole certificate in whole numbers: centre and approximate inverse from the start values by Newton steps on Taylor models, the parametric Krawczyk test with the radii of the record (made larger where a row fails), hulls and flags. texts(certs, namespace, module) -> the kernel checks and the data as two texts; slanted_boxes.compact writes the centres by their digits, slanted_boxes.merge joins both texts to one module."""
import sys, os
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
import taylor_models as T, tube_check as C, enclosures as E, facts as F, literals as IO, row_programs as LP, slanted_boxes as SL
CENTRE = 'compact'      # compact = digits written out (SWXC.px, fastest), kernel = the kernel computes them (small texts, 3 to 5 times slower), full = packed numbers
sys.set_int_max_str_digits(0); lit = IO.lit; M = H + '/rows/'; RP, RO = LP.read_prog(M + 'RowsFM1.lean'); KP, KO = LP.read_prog(M + 'KillFM1.lean'); PP, PO = LP.read_prog(M + 'PlainF.lean')
def tune(A_, B, n, S=64):
    """radii = fixed point of r = 9/8 (A + B r / 2^S)"""
    r = [max(1, 3 * a) for a in A_]
    for _ in range(60):
        q = [max(1, (9 * (A_[a] + sum(B[a][b] * r[b] for b in range(2 * n)) // 2 ** S + 1)) // 8 + 1) for a in range(2 * n)]
        if max(q) >> 80: return None
        if all(abs(x - y) * 1000 <= x for x, y in zip(q, r)): return q
        r = q
    return r
def lift(A_, B, rad, pc, up, S=64):
    """only the radii whose row fails (from pc per cent on) get more than their row needs, up = (9, 8) an eighth, (5, 4) a quarter (the prefix adds some units of rounding, which the smallest radius, a2, feels first); the others stay"""
    q = []
    for a in range(len(rad)):
        need = A_[a] + sum(B[a][b] * rad[b] for b in range(len(rad))) // 2 ** S + 1; q.append(need * up[0] // up[1] + 1 if need * 100 >= rad[a] * pc else rad[a])
    return q
def cert(r, Ks=None, way=''):      # way: how radii are made larger when those of the record fail. Nothing: only the failing ones, an eighth above what their row needs; q: only the failing ones, a quarter above; w: all of them anew. Three editions of this program within the first round of files
    m3, ms = SL.slopes(r); pc = [int(v) for v in r['pc']] if 'pc' in r else [v << 4 for v in r['box']['pc60']]; h = [int(v) for v in r['h']] if 'h' in r else [v << 4 for v in r['box']['h60']]
    W = int(r.get('kitW') or r.get('W') or 192); cd, yd, gR, gM = r.get('orders') or r.get('cfg') or (8, 4, 12, 7); fl = r.get('flags') or {}; assert not (fl.get('zeroL') and fl.get('d35L')), (r.get('id'), 'two flags')
    prog, out = SL.sh_prog(pc[0], m3, ms, RP), SL.sh_out(RO); x0 = [tuple(int(a) for a in v) for v in r['x0']]; y0 = [[tuple(int(a) for a in v) for v in w] for w in (r.get('y0') or r['Y0'])]; rR, rI = [int(v) for v in r['rR']], [int(v) for v in r['rI']]
    Ks = Ks or [T.mk_kit(g, 64, W) for g in range(max(cd, yd, gR, gM) + 1)]; X, Y = C.newton(Ks, 3, 6, cd, yd, pc, h, x0, y0, prog, out)
    ok, worst, a, b = C.checkCore(Ks[gR], Ks[gM], Ks[cd], Ks[yd], 3, 6, prog, out, pc, h, rR, rI, X, Y, detail=True); tuned = 0
    while not ok and tuned < 10:
        q = lift(a, b, rR + rI, 100 if tuned < 3 else 98, (5, 4) if way == 'q' else (9, 8)) if tuned < 6 and worst < 1.5 and way != 'w' else tune(a, b, 6)
        if q is None: break
        tuned += 1; rR, rI = q[:6], q[6:]; ok, worst, a, b = C.checkCore(Ks[gR], Ks[gM], Ks[cd], Ks[yd], 3, 6, prog, out, pc, h, rR, rI, X, Y, detail=True)
    assert ok, (r.get('id'), 'certificate', worst); envM = E.envMof(Ks[gR], Ks[gM], 6, pc, h, rR, rI, E.xR(Ks[gR], Ks[cd], X)); typ = 'none' if F.flagB(Ks[gM], 'none', envM) else 'zeroL' if F.flagB(Ks[gM], 'zeroL', envM) else 'd35L'
    q = F.fact_data(Ks[gR], Ks[gM], Ks[cd], pc, h, rR, rI, X, PP, PO, KP, KO, typ); assert q['pos'] and q['flag'] and q['hulls_ok'], (r.get('id'), 'tests', q['pos'], q['flag'], q['hulls_ok']); assert SL.pos_sb(pc, h, m3, ms), (r.get('id'), 'positive')
    KM = Ks[gM]; envS = SL.sh_env(T, F, KM, pc[0], m3, ms, envM); kt = E.kmulT(KM, envS, KP, C.getD(KO, 0, 0), C.getD(KO, 1, 0)); t1 = bool(E.posT(KM, kt[1]) or E.negT(KM, kt[1])) and (gR, gM, cd, W) == (12, 7, 8, 192)     # SCSL.killK0S: both lifts dead
    CH = [(0,) + tuple(F.hull_data(KM, C.getD(envM, 4 + c, T.czero))) for c in range(5)]     # rectangles of e, d35, d12/e, d13/d35, d23/(e d35)
    return dict(t1=t1, CH=CH, id=r.get('id', ''), W=W, cfg=(gR, gM, cd, yd), pc=pc, h=h, m3=m3, ms=ms, x0=x0, y0=y0, rR=rR, rI=rI, X=X, Y=Y, typ=typ, HD=q['HD'], A2D=q['A2D'], worst=worst, tuned=tuned)
def texts(certs, ns, mod):
    c = certs[0]; cfg, W = c['cfg'], c['W']; assert all((x['cfg'], x['W']) == (cfg, W) for x in certs), 'one kit a module'; gR, gM, cd, yd = cfg; km, kn = {160: ('MixTMKitLok160V1', 'MixTMKits5'), 192: ('MixTMKitLok192V1', 'MixTMKitsW192')}[W]
    pm = lambda p: '⟨%s, %d, %d⟩' % (lit(p.v), p.e, p.bd); cl = lambda z: '(%s, %s)' % (pm(z[0]), pm(z[1]))
    L = ['import SCSL.FastS3', 'import ' + km, '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '', '/-! generated by scLeaf1 gen_single_slant_v1.py (KERNEL file, SLANTED boxes): %d single certificates (factored mix1, config %d/%d/%d/%d, S 64, W %d) -/' % (len(certs), cd, yd, gR, gM, W), '',
         'namespace ' + ns, '', 'open MixTM5 MixTMC6 MixTMS ' + kn, '', 'noncomputable section', '']; D = []; k = 'K%d K%d K%d K%d K%d_lok K%d_lok' % (gR, gM, cd, yd, gR, gM)
    for i, x in enumerate(certs):
        n = 'c%d' % i; a = x['A2D']; ty = 'MixHoTM.Cell.Ty.' + x['typ']; t = '%s_S %s_pc %s_h %s_rR %s_rI %s_nw.1 %s_nw.2 %s_HD %s_A2' % ((n,) * 9)
        L += ['-- %s worst %.3f typ %s' % (x['id'], x['worst'], x['typ']), 'noncomputable def %s_pc : List Int := [%s]' % (n, ', '.join(map(lit, x['pc']))), 'noncomputable def %s_h : List Int := [%s]' % (n, ', '.join(map(lit, x['h']))), 'noncomputable def %s_S : SCSL.Sl := ⟨%s, %s⟩' % (n, lit(x['m3']), lit(x['ms'])),
              'noncomputable def %s_rR : List Nat := [%s]' % (n, ', '.join(map(str, x['rR']))), 'noncomputable def %s_rI : List Nat := [%s]' % (n, ', '.join(map(str, x['rI']))), 'noncomputable def %s_HD : List HullD := [%s]' % (n, ', '.join('(%d, %s, %s, %d, %d, %d)' % (d[0], lit(d[1]), lit(d[2]), d[3], d[4], d[5]) for d in x['HD'])),
              'noncomputable def %s_A2 : ℤ × ℤ × ℕ × ℕ × ℕ := (%s, %s, %d, %d, %d)' % (n, lit(a[0]), lit(a[1]), a[2], a[3], a[4]), *(['noncomputable def %s_X : List CT := [%s]' % (n, ', '.join(cl(z) for z in x['X'])), 'noncomputable def %s_Y : List (List CT) := [%s]' % (n, ', '.join('[' + ', '.join(cl(z) for z in w) + ']' for w in x['Y'])),
              'noncomputable def %s_nw : List CT × List (List CT) := (%s_X, %s_Y)' % (n, n, n)] if CENTRE != 'kernel' else ['noncomputable def %s_x0 : List (Int × Int) := [%s]' % (n, ', '.join('(%s, %s)' % (lit(p), lit(q)) for p, q in x['x0'])), 'noncomputable def %s_y0 : List (List (Int × Int)) := [%s]' % (n, ', '.join('[' + ', '.join('(%s, %s)' % (lit(p), lit(q)) for p, q in w) + ']' for w in x['y0'])),
              'noncomputable def %s_nw : List CT × List (List CT) := newton Ks 3 6 %d %d %s_pc %s_h %s_x0 %s_y0 (SCSL.shP (%s_pc.getD 0 0) %s_S MixHoTM.RowsFM1.prog) (SCSL.shO MixHoTM.RowsFM1.out)' % (n, cd, yd, n, n, n, n, n, n)]), 'noncomputable def %s_ck : Bool := SCSL.checkFactS %s %s MixHoTM.PlainF.prog MixHoTM.PlainF.out %s' % (n, k, ty, t), 'noncomputable def %s_CH : List HullD := [%s]' % (n, ', '.join('(%d, %s, %s, %d, %d, %d)' % (d[0], lit(d[1]), lit(d[2]), d[3], d[4], d[5]) for d in x['CH']))]
        kl = 'SCSL.killK0S K%d K%d K%d K%d_lok %s_S %s_pc %s_h %s_rR %s_rI %s_nw.1' % (gR, gM, cd, gM, n, n, n, n, n, n); cb = 'SCSL.chB K%d (envMof K%d K%d 6 %s_pc %s_h %s_rR %s_rI (xR K%d K%d %s_nw.1)) %s_CH' % (gM, gR, gM, n, n, n, n, gR, cd, n, n)
        if x['t1']: L += ['set_option maxHeartbeats 0 in', 'theorem %s_all : (%s_ck && (%s && %s)) = true := by scs_all' % (n, n, kl, cb), 'theorem %s_ok : %s_ck = true := SCSL.all1 %s_all' % (n, n, n), 'theorem %s_t1 : %s = true := SCSL.all2 %s_all' % (n, kl, n), 'theorem %s_ch : %s = true := SCSL.all3 %s_all' % (n, cb, n)]
        else: L += ['set_option maxHeartbeats 0 in', 'theorem %s_ok : %s_ck = true := by scs_fast' % (n, n), 'set_option maxHeartbeats 0 in', 'theorem %s_ch : %s = true := by decide +kernel' % (n, cb)]
        L += ['theorem %s_po : SCSL.posSB %s_pc %s_h %s_S = true := by decide +kernel' % (n, n, n, n), '']
        D += ['noncomputable def %s_data : MixHoTM.Cell.FactCertData :=' % n, '  SCSL.factDataS %s rfl rfl rfl %s MixHoTM.PlainF.prog MixHoTM.PlainF.out plainF_ok plainF_hyp %s %s_po %s_ok' % (k, ty, t, n, n)] + (['theorem %s_dead : ∀ b ∈ (MixHoTM.Cell.factCert %s_data).bset, DeadB b :=' % (n, n), '  SCSL.dead_t1S %s rfl rfl rfl %s MixHoTM.PlainF.prog MixHoTM.PlainF.out plainF_ok plainF_hyp %s %s_po %s_ok %s_t1' % (k, ty, t, n, n, n)] if x['t1'] else []) + ['theorem %s_chart : SCSL.ChartIn (MixHoTM.Cell.factSlot %s_data) (SCSL.chRec %s_CH) :=' % (n, n, n), '  SCSL.chartIn_singleS %s rfl rfl rfl %s MixHoTM.PlainF.prog MixHoTM.PlainF.out plainF_ok plainF_hyp %s %s_S %s_po %s_ok %s_CH (by decide +kernel) %s_ch' % (k, ty, t.split(' ', 1)[1], n, n, n, n, n), '']
    L += ['end', '', '#print axioms c0_ok', 'end ' + ns]
    D = ['import SCSL.KillT1V1', 'import SCSL.ChartV1', 'import MixTMSlotLiftsV1', 'import ' + mod, '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '', '/-! generated by scLeaf1 gen_single_slant_v1.py (DATA file for %s): %d census data values over slanted boxes (`SCSL.factDataS`) -/' % (mod, len(certs)), '', 'namespace ' + ns, '', 'open MixTM5 MixTMC6 MixTMS ' + kn, '', 'noncomputable section', ''] + D + ['end', '', '#print axioms c0_data', '#print axioms c0_chart'] + (['#print axioms c0_dead'] if certs[0]['t1'] else []) + ['end ' + ns]
    return '\n'.join(L) + '\n', '\n'.join(D) + '\n'
