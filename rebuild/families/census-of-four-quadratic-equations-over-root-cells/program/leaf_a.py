"""The Lean text of one leaf, first form (family QE1)."""
import os
BASE = os.path.dirname(os.path.abspath(__file__))
import sys, math, importlib.util
import numpy as np
P = os.path.join(BASE, 'search_a.py')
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
            out2 = [coef[idx[i, j, k]] for k in range(Dp + 1 - i - j)]
            while out2 and int(round(out2[-1].real * SC)) == 0 and (int(round(out2[-1].imag * SC)) == 0):
                out2.pop()
            out1.append(out2)
        while out1 and (not out1[-1]):
            out1.pop()
        out0.append(out1)
    while out0 and (not out0[-1]):
        out0.pop()
    return '[' + ', '.join(('[' + ', '.join(('[' + ', '.join((gi(v) for v in l2)) + ']' for l2 in l1)) + ']' for l1 in out0)) + ']'

def rec_data(R, rr, D, DY, escaper=False):
    y, Y = (rr['y'], rr['Y'])
    if escaper or rr['kill'] == 'g':
        kill = '.g'
    else:
        kill = '.r %d %d' % (rr['kill'][1], rr['kill'][2])
    c0 = y[0][:, 0]
    jn = int(np.argmax(np.abs(c0)))
    return dict(c=[p3(R, y[0][j], D) for j in range(4)], Y=[[p3(R, Y[0][i, j], DY) for j in range(4)] for i in range(4)], r=int(math.ceil(rr['r'] * SC)), jn=jn, kill=kill)

def rec_lines(name, rr):
    return ['noncomputable def %s : TRec :=' % name, '  { c := [%s],' % ', '.join(rr['c']), '    Y := [%s],' % ', '.join(('[' + ', '.join(row) + ']' for row in rr['Y'])), '    Z := [], r := %d, jn := %d, kill := %s }' % (rr['r'], rr['jn'], rr['kill']), '']

def emit(outfile, mod, cname, lo, hi, D, DY, DF, DM, DK):
    te.TRUNC.update({'DF': DF, 'DM': DM, 'DK': DK, 'Z': 0})
    R = te.ring(D)
    pc = [(lo[t] + hi[t]) // 2 for t in range(3)] + [te.c1.S3C]
    h_int = [(hi[t] - lo[t]) // 2 for t in range(3)] + [te.c1.S3H]
    assert all((2 * pc[t] == lo[t] + hi[t] and 2 * h_int[t] == hi[t] - lo[t] for t in range(3)))
    res = t4.class_check(cname, pc, h_int, D, DY, want_records=True)
    esc = not res['ok'] and bool(res.get('esc'))
    if not res['ok'] and (not esc):
        raise RuntimeError('class check fails: %s' % res.get('why'))
    recs = [rec_data(R, rr, D, DY) for rr in res['recs']]
    allg = all((rr['kill'] == '.g' for rr in recs))
    pair = None if esc else res.get('pairrec')
    ca, cb = CLS[cname]
    imp = 'import RWKB4T.EscDef' if esc else 'import RWKB4T.PairDef' if pair else 'import RWKB4T.AllG'
    kind = ' + 1 ESCAPER resc' if esc else ' + 1 pair' if pair else ''
    L = [imp, '', 'set_option autoImplicit false', 'set_option maxRecDepth 200000', '', '/-! %s (rwkill1 gen_lean_v6): class %s, box lo %s hi %s (SC units), TDeg %d %d %d %d, Y degree %d, %d records%s. -/' % (mod, cname, lo, hi, D, DF, DM, DK, DY, len(recs), kind), '', 'namespace %s' % mod, '', 'open RWKB4T', '', 'def G : TDeg := ⟨%d, %d, %d, %d⟩' % (D, DF, DM, DK), 'def C : Cls := ⟨%s, %s⟩' % (ca, cb), 'def pc : List Int := [%s]' % ', '.join((str(x) for x in pc)), 'def h : List Int := [%s]' % ', '.join((str(x) for x in h_int)), '']
    for k, rr in enumerate(recs):
        L += rec_lines('r%d' % k, rr)
    names = ', '.join(('r%d' % k for k in range(len(recs))))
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
        L.append('  simp only [recsK, List.cons_append, List.nil_append, List.all_cons, List.all_nil, %s, kne, %s,' % (', '.join(('kn%d' % k for k in range(len(recs)))), ', '.join(('kl%d' % k for k in range(len(recs))))))
        L.append('    Bool.and_true, Bool.true_and]')
        L += ['', 'end %s' % mod, '']
        open(outfile, 'w').write('\n'.join(L))
        return dict(nrec=len(recs) + 1, allg=False, pair=False, esc=True, pc=pc[:3], h=h_int[:3], escy0=[[float(v.real), float(v.imag)] for v in er['y0']], escr=float(er['r']))
    L.append('noncomputable def recs : List TRec := [%s]' % names)
    L.append('')
    if pair:
        z, Yp = (pair['z'], pair['Y'])
        rp = int(math.ceil(pair['r'] * (1 + 1e-09) * SC))
        Ep = int(math.ceil(pair['E'] * SC)) + 2
        L.append('noncomputable def p : PRec :=')
        L.append('  { c := [%s],' % ', '.join((p3(R, z[0][k], D) for k in range(11))))
        L.append('    Y := [%s],' % ', '.join(('[' + ', '.join((p3(R, Yp[0][e, l], DY) for l in range(11))) + ']' for e in range(11))))
        L.append('    r := %d, E := %d, j0 := %d, jn := %d }' % (rp, Ep, pair['j0'], pair['jn']))
        L.append('')
    for k in range(len(recs)):
        L.append('theorem ok%d : recOK G C pc h r%d = true := by decide +kernel' % (k, k))
    L.append('theorem okbox : boxOK pc h = true := by decide +kernel')
    L.append('theorem okpairs : pairsOK recs = true := by decide +kernel')
    if pair:
        for k in range(len(recs)):
            L.append('theorem dp%d : disjRP r%d p = true := by decide +kernel' % (k, k))
        L.append('theorem okP : pairOK G C pc h p = true := by decide +kernel')
        L.append('')
        L.append('theorem cert : certCl G C pc h recs p = true := by')
        L.append('  unfold certCl')
        L.append('  rw [okbox, okpairs, okP]')
        L.append('  simp only [recs, List.all_cons, List.all_nil, %s, %s, Bool.and_true]' % (', '.join(('ok%d' % k for k in range(len(recs)))), ', '.join(('dp%d' % k for k in range(len(recs))))))
    else:
        if allg:
            L.append('theorem allg : allGT recs = true := by decide +kernel')
        L.append('')
        L.append('theorem cert : certT G C pc h recs = true := by')
        L.append('  unfold certT')
        L.append('  rw [okbox, okpairs]')
        L.append('  simp only [recs, List.all_cons, List.all_nil, %s, Bool.and_true]' % ', '.join(('ok%d' % k for k in range(len(recs)))))
    L += ['', 'end %s' % mod, '']
    open(outfile, 'w').write('\n'.join(L))
    return dict(nrec=len(recs), allg=allg and (not pair), pair=bool(pair), esc=False, pc=pc[:3], h=h_int[:3])
