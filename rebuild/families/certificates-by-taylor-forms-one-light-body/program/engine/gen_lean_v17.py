import sys, os, math, importlib.util
import numpy as np

P = __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'taylor_eng_v15.py')
ALLOW_ESCL = os.environ.get('GEN_ALLOW_ESCL') == '1'
ALLOW_ESCP = os.environ.get('GEN_ALLOW_ESCP') == '1'
ALLOW_ESCK = os.environ.get('GEN_ALLOW_ESCK') == '1'
spec = importlib.util.spec_from_file_location('t4', P)
t4 = importlib.util.module_from_spec(spec)
saved = sys.argv
sys.argv = ['x']
spec.loader.exec_module(t4)
sys.argv = saved
te = t4.te
SC = 2 ** 80
CLS = {'11': ('tone', 'tone'), '1w': ('tone', 'omT'), 'w1': ('omT', 'tone'), 'ww': ('omT', 'omT'), 'ww2': ('omT', 'om2T')}

def gi(z):
    return '⟨%d, %d⟩' % (int(round(z.real * SC)), int(round(z.imag * SC)))

def p3(R, coef, Dp):
    idx = {m: i for i, m in enumerate(R.mon)}
    out0 = []
    for i in range(Dp + 1):
        out1 = []
        for j in range(Dp + 1 - i):
            out2 = [coef[idx[(i, j, k)]] for k in range(Dp + 1 - i - j)]
            while out2 and int(round(out2[-1].real * SC)) == 0 and int(round(out2[-1].imag * SC)) == 0:
                out2.pop()
            out1.append(out2)
        while out1 and not out1[-1]:
            out1.pop()
        out0.append(out1)
    while out0 and not out0[-1]:
        out0.pop()
    return '[' + ', '.join('[' + ', '.join('[' + ', '.join(gi(v) for v in l2) + ']' for l2 in l1) + ']' for l1 in out0) + ']'

def rec_data(R, rr, D, DY, escaper=False):
    y, Y = rr['y'], rr['Y']
    if escaper or rr['kill'] == 'g':
        kill = '.g'
    else:
        kill = '.r %d %d' % (rr['kill'][1], rr['kill'][2])
    c0 = y[0][:, 0]
    jn = int(np.argmax(np.abs(c0)))
    return dict(c=[p3(R, y[0][j], D) for j in range(4)],
                Y=[[p3(R, Y[0][i, j], DY) for j in range(4)] for i in range(4)],
                r=int(math.ceil(rr['r'] * SC)), jn=jn, kill=kill)

def rec_lines(name, rr):
    return ['noncomputable def %s : TRec :=' % name,
            '  { c := [%s],' % ', '.join(rr['c']),
            '    Y := [%s],' % ', '.join('[' + ', '.join(row) + ']' for row in rr['Y']),
            '    Z := [], r := %d, jn := %d, kill := %s }' % (rr['r'], rr['jn'], rr['kill']), '']

def emit_core(mod, cname, lo, hi, D, DY, DF, DM, DK):

    te.TRUNC.update({'DF': DF, 'DM': DM, 'DK': DK, 'Z': 0})
    R = te.ring(D)
    pc = [(lo[t] + hi[t]) // 2 for t in range(3)] + [te.c1.S3C]
    h_int = [(hi[t] - lo[t]) // 2 for t in range(3)] + [te.c1.S3H]
    assert all(2 * pc[t] == lo[t] + hi[t] and 2 * h_int[t] == hi[t] - lo[t] for t in range(3))
    res = t4.class_check(cname, pc, h_int, D, DY, want_records=True, allow_escL=ALLOW_ESCL, allow_escP=ALLOW_ESCP,
                         allow_escK=ALLOW_ESCK)
    esc = (not res['ok']) and bool(res.get('esc'))
    if not res['ok'] and not esc:
        raise RuntimeError('class check fails: %s' % res.get('why'))
    recs = [rec_data(R, rr, D, DY) for rr in res['recs']]
    allg = all(rr['kill'] == '.g' for rr in recs)
    pair = None if esc else res.get('pairrec')
    ca, cb = CLS[cname]

    flags = [rr['kill'] != '.g' for rr in recs]
    b3 = all((rr['kill'] == '.g') or bool(raw.get('uk')) for rr, raw in zip(recs, res['recs']))
    if esc and not res.get('escL') and not res.get('escP') and not res.get('escK'):
        b3 = b3 and bool(res['escrec'].get('uk'))
    elif res.get('escL') or res.get('escP') or res.get('escK'):
        b3 = False
    imp = 'import RWKB4T.EscDef' if esc else ('import RWKB4T.PairDefK' if pair else 'import RWKB4T.AllG')
    if b3:
        imp += '\nimport P1CN2B3.TGUDefT'
    bl = lambda fl: '[%s]' % ', '.join('true' if f else 'false' for f in fl)
    kind = ' + 1 ESCAPER resc' if esc else (' + %d pair records (certClK)' % len(res.get('pairrecs') or []) if pair else '')
    L = ['/-! %s (gen_lean_v9): class %s, box lo %s hi %s (SC units), TDeg %d %d %d %d, Y degree %d, %d records%s. -/' % (
             mod, cname, lo, hi, D, DF, DM, DK, DY, len(recs), kind),
         '', 'namespace %s' % mod, '', 'open RWKB4T', '',
         'def G : TDeg := ⟨%d, %d, %d, %d⟩' % (D, DF, DM, DK),
         'def C : Cls := ⟨%s, %s⟩' % (ca, cb),
         'def pc : List Int := [%s]' % ', '.join(str(x) for x in pc),
         'def h : List Int := [%s]' % ', '.join(str(x) for x in h_int), '']
    for k, rr in enumerate(recs):
        L += rec_lines('r%d' % k, rr)
    names = ', '.join('r%d' % k for k in range(len(recs)))
    if res.get('escK'):

        ers, prsE = res['escrecs'], res['pairrecs']
        L[0] = L[0].replace(kind + '. -/', ' + %d escapers + %d KILLED PAIRS (certTELK). -/' % (len(ers), len(prsE)))
        for i, er in enumerate(ers):
            L += rec_lines('e%d' % i, rec_data(R, er, D, DY, escaper=True))
        for l, pr in enumerate(prsE):
            z, Yp = pr['z'], pr['Y']
            rp = int(math.ceil(pr['r'] * (1 + 1e-9) * SC))
            Ep = int(math.ceil(pr['E'] * SC)) + 2
            L.append('noncomputable def p%d : PRec :=' % l)
            L.append('  { c := [%s],' % ', '.join(p3(R, z[0][k], D) for k in range(11)))
            L.append('    Y := [%s],' % ', '.join('[' + ', '.join(p3(R, Yp[0][e, m], DY) for m in range(11)) + ']' for e in range(11)))
            L.append('    r := %d, E := %d, j0 := %d, jn := %d }' % (rp, Ep, pr['j0'], pr['jn']))
            L.append('')
        enames = ', '.join('e%d' % i for i in range(len(ers)))
        L.append('noncomputable def recsK : List TRec := [%s]' % names)
        L.append('noncomputable def rescs : List TRec := [%s]' % enames)
        L.append('noncomputable def ps : List PRec := [%s]' % ', '.join('p%d' % l for l in range(len(prsE))))
        L.append('')
        for k in range(len(recs)):
            L.append('theorem kn%d : (krawOK G C pc h r%d && nzOK r%d) = true := by decide +kernel' % (k, k, k))
            L.append('theorem kl%d : killOK G pc h r%d = true := by decide +kernel' % (k, k))
        for i in range(len(ers)):
            L.append('theorem kne%d : (krawOK G C pc h e%d && nzOK e%d) = true := by decide +kernel' % (i, i, i))
        dps = []
        for l in range(len(prsE)):
            L.append('theorem okP%d : pairOK G C pc h p%d = true := by decide +kernel' % (l, l))
            for k in range(len(recs)):
                L.append('theorem dpK%d_%d : disjRP r%d p%d = true := by decide +kernel' % (k, l, k, l))
                dps.append('dpK%d_%d' % (k, l))
            for i in range(len(ers)):
                L.append('theorem dpE%d_%d : disjRP e%d p%d = true := by decide +kernel' % (i, l, i, l))
                dps.append('dpE%d_%d' % (i, l))
        L.append('theorem okpp : ppairsOK ps = true := by decide +kernel')
        L.append('theorem okbox : boxOK pc h = true := by decide +kernel')
        L.append('theorem okpairs : pairsOK (recsK ++ rescs) = true := by decide +kernel')
        L.append('')
        L.append('theorem cert : certTELK G C pc h recsK rescs ps = true := by')
        L.append('  unfold certTELK')
        L.append('  rw [okbox, okpairs, okpp]')
        lemmas = ['kn%d' % k for k in range(len(recs))] + ['kne%d' % i for i in range(len(ers))] + dps + \
                 ['okP%d' % l for l in range(len(prsE))] + ['kl%d' % k for k in range(len(recs))]
        L.append('  simp only [recsK, rescs, ps, List.cons_append, List.nil_append, List.all_cons, List.all_nil, %s,' % ', '.join(lemmas))
        L.append('    Bool.and_true, Bool.true_and]')
        L += ['', 'end %s' % mod, '']
        return ['import RWKB4T.EscTLK'], L, dict(nrec=len(recs) + len(ers) + 2 * len(prsE), allg=False, pair=False, esc=True,
                                                escK=True, escP=False, nesc=len(ers), npairs=len(prsE), pc=pc[:3], h=h_int[:3], b3=False,
                                                escy0s=[[[float(v.real), float(v.imag)] for v in er['y0']] for er in ers],
                                                escrs=[float(er['r']) for er in ers])
    if res.get('escP'):

        ers, prsE = res['escrecs'], res['pairrecs']
        L[0] = L[0].replace(kind + '. -/', ' + %d escapers + %d ESCAPER PAIRS (certTELP). -/' % (len(ers), len(prsE)))
        for i, er in enumerate(ers):
            L += rec_lines('e%d' % i, rec_data(R, er, D, DY, escaper=True))
        for l, pr in enumerate(prsE):
            z, Yp = pr['z'], pr['Y']
            rp = int(math.ceil(pr['r'] * (1 + 1e-9) * SC))
            Ep = int(math.ceil(pr['E'] * SC)) + 2
            L.append('noncomputable def p%d : PRec :=' % l)
            L.append('  { c := [%s],' % ', '.join(p3(R, z[0][k], D) for k in range(11)))
            L.append('    Y := [%s],' % ', '.join('[' + ', '.join(p3(R, Yp[0][e, m], DY) for m in range(11)) + ']' for e in range(11)))
            L.append('    r := %d, E := %d, j0 := %d, jn := %d }' % (rp, Ep, pr['j0'], pr['jn']))
            L.append('')
        enames = ', '.join('e%d' % i for i in range(len(ers)))
        L.append('noncomputable def recsK : List TRec := [%s]' % names)
        L.append('noncomputable def rescs : List TRec := [%s]' % enames)
        L.append('noncomputable def ps : List PRec := [%s]' % ', '.join('p%d' % l for l in range(len(prsE))))
        L.append('')
        for k in range(len(recs)):
            L.append('theorem kn%d : (krawOK G C pc h r%d && nzOK r%d) = true := by decide +kernel' % (k, k, k))
            L.append('theorem kl%d : killOK G pc h r%d = true := by decide +kernel' % (k, k))
        for i in range(len(ers)):
            L.append('theorem kne%d : (krawOK G C pc h e%d && nzOK e%d) = true := by decide +kernel' % (i, i, i))
        dps = []
        for l in range(len(prsE)):
            L.append('theorem okP%d : pairOKnk G C pc h p%d = true := by decide +kernel' % (l, l))
            for k in range(len(recs)):
                L.append('theorem dpK%d_%d : disjRP r%d p%d = true := by decide +kernel' % (k, l, k, l))
                dps.append('dpK%d_%d' % (k, l))
            for i in range(len(ers)):
                L.append('theorem dpE%d_%d : disjRP e%d p%d = true := by decide +kernel' % (i, l, i, l))
                dps.append('dpE%d_%d' % (i, l))
        L.append('theorem okpp : ppairsOK ps = true := by decide +kernel')
        L.append('theorem okbox : boxOK pc h = true := by decide +kernel')
        L.append('theorem okpairs : pairsOK (recsK ++ rescs) = true := by decide +kernel')
        L.append('')
        L.append('theorem cert : certTELP G C pc h recsK rescs ps = true := by')
        L.append('  unfold certTELP')
        L.append('  rw [okbox, okpairs, okpp]')
        lemmas = ['kn%d' % k for k in range(len(recs))] + ['kne%d' % i for i in range(len(ers))] + dps + \
                 ['okP%d' % l for l in range(len(prsE))] + ['kl%d' % k for k in range(len(recs))]
        L.append('  simp only [recsK, rescs, ps, List.cons_append, List.nil_append, List.all_cons, List.all_nil, %s,' % ', '.join(lemmas))
        L.append('    Bool.and_true, Bool.true_and]')
        L += ['', 'end %s' % mod, '']
        return ['import RWKB4T.EscTLP'], L, dict(nrec=len(recs) + len(ers) + 2 * len(prsE), allg=False, pair=False, esc=True,
                                                escP=True, nesc=len(ers), npairs=len(prsE), pc=pc[:3], h=h_int[:3], b3=False,
                                                escy0s=[[[float(v.real), float(v.imag)] for v in er['y0']] for er in ers],
                                                escrs=[float(er['r']) for er in ers])
    if res.get('escL'):

        ers = res['escrecs']
        L[0] = L[0].replace(kind + '. -/', ' + %d ESCAPERS e0.. (certTEL). -/' % len(ers))
        for i, er in enumerate(ers):
            L += rec_lines('e%d' % i, rec_data(R, er, D, DY, escaper=True))
        enames = ', '.join('e%d' % i for i in range(len(ers)))
        L.append('noncomputable def recsK : List TRec := [%s]' % names)
        L.append('noncomputable def rescs : List TRec := [%s]' % enames)
        L.append('')
        for k in range(len(recs)):
            L.append('theorem kn%d : (krawOK G C pc h r%d && nzOK r%d) = true := by decide +kernel' % (k, k, k))
            L.append('theorem kl%d : killOK G pc h r%d = true := by decide +kernel' % (k, k))
        for i in range(len(ers)):
            L.append('theorem kne%d : (krawOK G C pc h e%d && nzOK e%d) = true := by decide +kernel' % (i, i, i))
        L.append('theorem okbox : boxOK pc h = true := by decide +kernel')
        L.append('theorem okpairs : pairsOK (recsK ++ rescs) = true := by decide +kernel')
        L.append('')
        L.append('theorem cert : certTEL G C pc h recsK rescs = true := by')
        L.append('  unfold certTEL')
        L.append('  rw [okbox, okpairs]')
        L.append('  simp only [recsK, rescs, List.cons_append, List.nil_append, List.all_cons, List.all_nil, %s, %s, %s,' % (
            ', '.join('kn%d' % k for k in range(len(recs))), ', '.join('kne%d' % i for i in range(len(ers))),
            ', '.join('kl%d' % k for k in range(len(recs)))))
        L.append('    Bool.and_true, Bool.true_and]')
        L += ['', 'end %s' % mod, '']
        return ['import RWKB4T.EscTL'], L, dict(nrec=len(recs) + len(ers), allg=False, pair=False, esc=True, escL=True, nesc=len(ers),
                                              pc=pc[:3], h=h_int[:3], b3=False,
                                              escy0s=[[[float(v.real), float(v.imag)] for v in er['y0']] for er in ers],
                                              escrs=[float(er['r']) for er in ers])
    if esc:
        er = res['escrec']
        L += rec_lines('resc', rec_data(R, er, D, DY, escaper=True))
        L.append('noncomputable def recsK : List TRec := [%s]' % names)
        L.append('')
        for k in range(len(recs)):
            L.append('theorem kn%d : (krawOK G C pc h r%d && nzOK r%d) = true := by decide +kernel' % (k, k, k))
            L.append('theorem kl%d : killOK G pc h r%d = true := by decide +kernel' % (k, k))
        L.append('theorem kne : (krawOK G C pc h resc && nzOK resc) = true := by decide +kernel')
        L.append('theorem okbox : boxOK pc h = true := by decide +kernel')
        L.append('theorem okpairs : pairsOK (recsK ++ [resc]) = true := by decide +kernel')
        L.append('')
        L.append('theorem cert : certTE G C pc h recsK resc = true := by')
        L.append('  unfold certTE')
        L.append('  rw [okbox, okpairs]')
        L.append('  simp only [recsK, List.cons_append, List.nil_append, List.all_cons, List.all_nil, %s, kne, %s,' % (
            ', '.join('kn%d' % k for k in range(len(recs))), ', '.join('kl%d' % k for k in range(len(recs)))))
        L.append('    Bool.and_true, Bool.true_and]')
        if b3:
            L += ['', 'def usK : List Bool := %s' % bl(flags),
                  'theorem kB3 : P1CN2B3.TGU.killsGUtE G recsK resc usK = true := by decide +kernel']
        L += ['', 'end %s' % mod, '']
        return imp.split('\n'), L, dict(nrec=len(recs) + 1, allg=False, pair=False, esc=True, pc=pc[:3], h=h_int[:3], b3=b3,
                                        escy0=[[float(v.real), float(v.imag)] for v in er['y0']], escr=float(er['r']))
    L.append('noncomputable def recs : List TRec := [%s]' % names)
    L.append('')
    prs = res.get('pairrecs') or []
    if pair:
        for l, pr in enumerate(prs):
            z, Yp = pr['z'], pr['Y']
            rp = int(math.ceil(pr['r'] * (1 + 1e-9) * SC))
            Ep = int(math.ceil(pr['E'] * SC)) + 2
            L.append('noncomputable def p%d : PRec :=' % l)
            L.append('  { c := [%s],' % ', '.join(p3(R, z[0][k], D) for k in range(11)))
            L.append('    Y := [%s],' % ', '.join('[' + ', '.join(p3(R, Yp[0][e, m], DY) for m in range(11)) + ']' for e in range(11)))
            L.append('    r := %d, E := %d, j0 := %d, jn := %d }' % (rp, Ep, pr['j0'], pr['jn']))
            L.append('')
        L.append('noncomputable def ps : List PRec := [%s]' % ', '.join('p%d' % l for l in range(len(prs))))
        L.append('')
    for k in range(len(recs)):
        L.append('theorem ok%d : recOK G C pc h r%d = true := by decide +kernel' % (k, k))
    L.append('theorem okbox : boxOK pc h = true := by decide +kernel')
    L.append('theorem okpairs : pairsOK recs = true := by decide +kernel')
    if pair:
        dps = []
        for k in range(len(recs)):
            for l in range(len(prs)):
                L.append('theorem dp%d_%d : disjRP r%d p%d = true := by decide +kernel' % (k, l, k, l))
                dps.append('dp%d_%d' % (k, l))
        for l in range(len(prs)):
            L.append('theorem okP%d : pairOK G C pc h p%d = true := by decide +kernel' % (l, l))
        L.append('theorem okpp : ppairsOK ps = true := by decide +kernel')
        L.append('')
        L.append('theorem cert : certClK G C pc h recs ps = true := by')
        L.append('  unfold certClK')
        L.append('  rw [okbox, okpairs, okpp]')
        L.append('  simp only [recs, ps, List.all_cons, List.all_nil, %s, %s, %s, Bool.and_true, Bool.true_and]' % (
            ', '.join('ok%d' % k for k in range(len(recs))), ', '.join(dps), ', '.join('okP%d' % l for l in range(len(prs)))))
        if b3:
            L += ['', 'def us : List Bool := %s' % bl(flags),
                  'theorem kB3 : P1CN2B3.TGU.killsGUt G recs us = true := by decide +kernel']
    else:
        if allg:
            L.append('theorem allg : allGT recs = true := by decide +kernel')
        L.append('')
        L.append('theorem cert : certT G C pc h recs = true := by')
        L.append('  unfold certT')
        L.append('  rw [okbox, okpairs]')
        L.append('  simp only [recs, List.all_cons, List.all_nil, %s, Bool.and_true]' % ', '.join('ok%d' % k for k in range(len(recs))))
        if b3:
            L += ['', 'def us : List Bool := %s' % bl(flags),
                  'theorem kB3 : P1CN2B3.TGU.killsGUt G recs us = true := by decide +kernel']
    L += ['', 'end %s' % mod, '']
    return imp.split('\n'), L, dict(nrec=len(recs), allg=(allg and not pair), pair=bool(pair), npairs=len(prs), esc=False,
                                    pc=pc[:3], h=h_int[:3], b3=b3)

HEADER = ['set_option autoImplicit false', 'set_option maxRecDepth 200000', '']

def emit(outfile, mod, cname, lo, hi, D, DY, DF, DM, DK):

    imps, body, info = emit_core(mod, cname, lo, hi, D, DY, DF, DM, DK)
    open(outfile, 'w').write('\n'.join(imps + [''] + HEADER + body))
    return info

def write_pack(outfile, imports, bodies, title):

    imps = sorted(set(i for il in imports for i in il if i.strip()))
    L = imps + [''] + HEADER + ['/-! %s -/' % title, '']
    for b in bodies:
        L += b + ['']
    open(outfile, 'w').write('\n'.join(L))

if __name__ == '__main__':
    a = sys.argv[1:]
    lo = [int(x) for x in a[3].split(',')]
    hi = [int(x) for x in a[4].split(',')]
    print(emit(a[0], a[1], a[2], lo, hi, *[int(x) for x in a[5:10]]))
