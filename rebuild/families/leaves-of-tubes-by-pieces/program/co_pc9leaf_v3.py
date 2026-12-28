import same_digits  # first: abs, sum, square and cube roots with the last digits of the published files
import sys, os, json, math, time, re
sys.dont_write_bytecode = True; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import co_pc9reg_v3 as R9
R = R9.R5
P = R.P; z3, ls = P.z3, P.ls
OPEN = 'open NKDSharp.V1 NKDSharp.G GBC127A1.TP FFarGap1.ZFBoxNK BOXKIT1 BOXKIT1.NK BOXKIT1.NKK LBHCNK BulkKillR BulkKillN\nopen FarBoxP1.GlueG (HS LeafG)\n\n'


CG = ('HStart', 'HRen', 'HTri', 'HKill5', 'HQV6', 'H023V5', 'HSwap')
def cg(t):
    for n in CG: t = t.replace('NKDSharp3.%s.' % n, 'COPSG.%s.' % n)
    return re.sub(r'(?m)^def ', 'noncomputable def ', t)


def dat(i, C, k, D):
    if k == 'N': return cg(R9.N3.lean_dat(D, C, 'N%d' % i)).strip() + '\n'
    if k == 'E': return 'noncomputable def D%d : EDat := %s\n' % (i, P.E.lean(D))
    if k == 'H': return 'noncomputable def D%d : HDat := %s\n' % (i, P.hdat(D))
    if k == 'P': return 'noncomputable def D%d : PDat := %s\n' % (i, P.PT.lean(D))
    if k == 'F': return 'noncomputable def D%d : FDat := %s\n' % (i, P.CT.lean(D))
    if k == 'D': return 'noncomputable def D%d : DDat := %s\n' % (i, P.TW.lean(D))
    if 'gs' not in D: return P.t1dat(i, C, D)
    o = P.t1dat(i, C, D); a = 'noncomputable def T%d : T1DatE where\n' % i; assert o.count(a) == 1
    return o.replace(a, 'noncomputable def E%d : T1DatE where\n' % i) + 'noncomputable def T%d : BulkKillT.T1DatM where\n  E := E%d\n  g1 := %s\n  g2 := %s\n' % (i, i, R.TS.sidetxt(D['gs'][0]), R.TS.sidetxt(D['gs'][1]))


def text(k, C, snd, tree):

    o = 'namespace T%s\n\ntheorem snd : NKSound %s := %s\n' % (k, C, snd); reg = [False]
    if tree[0] == 'whole':
        _, a, b, kd, D, c = tree; o += dat(0, C, kd, D)
        if kd == 'N': return o + 'theorem h0 : COPSG.HStart.chkS %s N0uh N0ul N0 = true := by decide +kernel\n\nend T%s\n\n/-- leaf of the glue -/\ntheorem lf_T%s {H : List HS} : LeafG H GiStd %s :=\n  leafG_GS T%s.snd rfl T%s.N0uh T%s.N0ul T%s.N0 T%s.h0\n\n' % (C, k, k, C, k, k, k, k, k), False
        chk = {'E': 'eChk %s D0', 'H': 'hChk %s D0', 'F': 'fChk %s D0', 'P': 'pChk %s D0', 'D': 'dChk %s D0', 'T': 'BulkKillT.t1ChkM %s T0' if kd == 'T' and 'gs' in D else 't1ChkE %s T0'}[kd] % C
        o += 'theorem h0 : %s = true := by decide +kernel\n' % chk; ar = '%s snd GiStd (ginv_std rfl) (MsetNK %s GiStd) Set.Subset.rfl' % (C, C)
        kill = {'E': 'kill6_energyG %s D0 h0', 'H': 'kill6_holdG %s D0 h0', 'F': 'kill6_coneG %s D0 h0', 'P': 'kill6_pairsG %s D0 h0', 'D': 'kill6_twoG %s D0 h0', 'T': 'BOXKIT1.NKK.kill6_of_T1P (BulkKillT.t1P_tubeM %s T0 h0)' if kd == 'T' and 'gs' in D else 'BOXKIT1.NKK.kill6_of_T1P (t1P_tubeG %s T0 h0)'}[kd] % ar
        return o + '\nend T%s\n\n/-- leaf of the glue -/\ntheorem lf_T%s {H : List HS} : LeafG H GiStd %s :=\n  LeafG.ofKill6 H GiStd T%s.snd (by\n    open T%s in exact %s)\n\n' % (k, k, C, k, k, kill), False
    out = []; n = [0]; used = []
    def go(t):
        i = n[0]; n[0] += 1; a, b = t[1], t[2]; hd = 'theorem kz%d : KOnK R0 %s %s %s := ' % (i, C, z3(a), z3(b))
        if t[0] == 'cut': l, q = go(t[5]), go(t[6]); out.append(hd + 'KOnK.cut%d %d kz%d kz%d\n' % (t[3], t[4], l, q)); return i
        if t[0] == 'out':
            if t[3] != 'sort' and t[3] not in used: used.append(t[3])
            out.append(hd + 'KOnK.outS snd rfl (by decide +kernel)\n'); return i
        _, a, b, kd, D, c = t; x = 'noncomputable def P%d : Pc := ⟨%s, %s, %s, %s⟩\n' % (i, ls(c['xA']), ls(c['xB']), ls(c['uPolys']), ls(c['rd'])) + dat(i, C if kd != 'N' else '(subC %s P%d)' % (C, i), kd, D)
        if kd == 'N': out.append(x + hd + 'KOnK.leafGS P%d N%duh N%dul N%d (by decide +kernel)\n' % (i, i, i, i)); return i
        y = {'E': '(KOn.leafE P%d D%d (by decide +kernel)).toZ', 'H': 'KOnZ.leafH P%d D%d (by decide +kernel)', 'F': 'KOnZ.leafF P%d D%d (by decide +kernel)', 'P': 'KOnZ.leafP P%d D%d (by decide +kernel)', 'D': '(KOn.leafD P%d D%d (by decide +kernel)).toZ', 'T': '(KOn.leafTM P%d T%d (by decide +kernel)).toZ' if kd == 'T' and 'gs' in D else '(KOn.leafTE P%d T%d (by decide +kernel)).toZ'}[kd] % (i, i)
        out.append(x + hd + 'KOnK.ofZ (%s)\n' % y); return i
    go(tree); reg[0] = bool(used); o += 'def R0 : List HS := [%s]\n' % ', '.join('⟨%d, %d, (%s)⟩' % (h[0], h[1], ', '.join('%d' % v for v in h[2])) for h in used) + ''.join(out) + 'theorem box : loA %s = %s ∧ hiA %s = %s := by decide +kernel\n\nend T%s\n\n' % (C, z3(tree[1]), C, z3(tree[2]), k)
    if reg[0]: return o + '/-- leaf of the glue for every region that contains the half-spaces of R0 -/\ntheorem lf_T%s {H : List HS} (hH : T%s.R0.all (hasHS H) = true) : LeafG H GiStd %s :=\n  leafG_stdK T%s.snd rfl T%s.box T%s.kz0 hH\n\n' % (k, k, C, k, k, k), True
    return o + '/-- leaf of the glue -/\ntheorem lf_T%s {H : List HS} : LeafG H GiStd %s :=\n  leafG_stdK T%s.snd rfl T%s.box T%s.kz0 rfl\n\n' % (k, C, k, k, k), False


if __name__ == '__main__':
    cf, ix, src, lp, lst, tab = sys.argv[1:7]; per = int(sys.argv[7]) if len(sys.argv) > 7 else 1
    rows = [l.rstrip('\n').split('\t') for l in open(ix)]; rows = [dict(zip(rows[0], r)) for r in rows[1:]]; want = None if lst == 'ALL' else {l.split()[0] for l in open(lst) if l.strip() and l[0] != '#'}
    use = [r for r in rows if (want is None or r['ns'] in want) and r['ver'] in ('1', '2')]; need = {int(r['line']) for r in use}; cs = {i: json.loads(l) for i, l in enumerate(x for x in open(cf) if x.strip()) if i in need}
    d = os.path.join(src, *lp.split('.')); os.makedirs(d, exist_ok=True); g = lambda r, a, i: r['rhoC'][i] / P.T64 * math.prod((v / P.T64) ** e for v, e in zip(a, r['G'][3 * i:3 * i + 3])); buf = []
    def flush():
        if not buf: return
        n = buf[0][0]; imps = sorted({x[1] for x in buf})
        open('%s/%s.lean' % (d, n), 'w').write(''.join('import %s\n' % m for m in imps) + 'import LBHCNK.PiecePV1\nimport COPSG.PieceV1\n' + ('import BulkKillT.T1SideV2\n' if any('BulkKillT.' in x[2] for x in buf) else '') + ('import NKDSharp.SoundV2\n' if any(x[4] for x in buf) else '') + '\nset_option autoImplicit false\nset_option maxRecDepth 100000\n\n/-! # %s.%s (generated by bulkKill1 py/bk_pc8leaf_v6.py): glue leaves of %d tubes, kills by lbHcS1K1\'s pieces over the region of the cover.  Standard axioms only. -/\n\nnamespace %s.%s\n\n' % (lp, n, len(buf), lp, n) + OPEN + ''.join(x[2] for x in buf) + 'end %s.%s\n\n' % (lp, n) + ''.join('#print axioms %s.%s.lf_T%s\n' % (lp, n, x[3]) for x in buf)); buf.clear()
    with open(tab, 'w') as o:
        for r in use:
            c = cs[int(r['line'])]; assert c['zero'] == r['zero'] and str(c['node']) == r['node']; t0 = time.time(); t, st = R9.solve(c); s = ','.join('%s:%d' % x for x in sorted(st['kinds'].items())); w = ''
            if t is None: a, b, q = st['bad']; m = [(x + y) / 2 for x, y in zip(a, b)]; w = q + ' at masses ' + ' '.join('%.5g' % g(c, m, i) for i in range(3)); o.write('\t'.join([r['ns'], 'OPEN', '-', '-', str(st['n']), s, '%.2f' % (time.time() - t0), r['zero'], r['node'], w]) + '\n'); o.flush(); continue
            k = r['k'] if 'k' in r else r['ns'].rsplit('.T', 1)[1]; k = r['ns'].rsplit('.T', 1)[1]; v2 = r['ver'] == '2'; tx, rg = text(k, r['ns'] + ('.cert.toNKCert' if v2 else '.cert'), ('NKDSharp.V2.checkNK2_sound _ %s.cert_ok' if v2 else 'nkSound_of_checkNK _ %s.cert_ok') % r['ns'], t); mn = '%s%sT%s' % ('W' if v2 else 'L', r['module'].rsplit('.', 1)[1][1:], k)
            if not buf: first = mn
            buf.append((first, r['module'], tx, '%s' % k, v2)); lm = '%s.%s' % (lp, first); o.write('\t'.join([r['ns'], 'OK', lm, ('(%s.lf_T%s (by decide +kernel))' if rg else '%s.lf_T%s') % (lm, k), str(st['n']), s, '%.2f' % (time.time() - t0), r['zero'], r['node'], '']) + '\n'); o.flush()
            if len(buf) >= per: flush()
        flush()
