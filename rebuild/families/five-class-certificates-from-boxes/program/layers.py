"""layers.py DATA MODULE OUT      writes the Lean text of one module  R1EW1.GF.<piece>_Z  or  R1EW1.GF.<piece>_L<k>

A piece of the space of masses is closed by layers in the third mass, m2 = A0 + A1 t1 + A2 t2 + u with u in a layer.  Between two layers there may be a gap of a few units in the last digits;
such a gap is closed by a thin layer of its own: all fifteen nonzero solutions of the class 11 over the box (t1, t2, u), each with a Krawczyk record for the whole box, and g (the sum of
mass * y^3) is not 0 at any of them.  The table keeps the boxes; every record is computed from its box.

DATA/layers.txt.xz, one line a file, fields with one blank between them:
  <name> <version of the writer> <piece it belongs to> <A0,A1,A2> <t1,t2,half widths of t1,t2> <layers> and, for a file _Z, <sigma> <margin> <roots> <where the roots stand>
  <layers>               name of the layer below:name of the layer above:u:half width of u;  ..   (scale 2^80);  at the end of a file _Z that has its layers in files of their own: a sign +
  <where the roots stand>   R:module,module,..  one root module for each root, or  G:glue module:module with the boxes of the roots, or  Y:the same two:kind module,
                            or  K: as Y, with the last lines of the file in DATA/ends
"""
import os, sys, lzma
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
S3 = ['2093920942154385339393396', '1']
END = {}                 # the last lines of the files with a tube of their own, DATA/ends/<name>.txt


def census(A, pc, h):
    import mpmath as mp, class_certificate as b4
    gk, SC = b4.gk, b4.gk.SC; mp.mp.dps = 50; A0, A1, A2 = A
    third = b4.add(b4.add(b4.add(b4.cst(A0, 0), b4.mul(b4.cst(A1, 0), b4.var(0))), b4.mul(b4.cst(A2, 0), b4.var(1))), b4.var(2)); S2 = lambda i: third if i == 2 else b4.var(i)
    F = [gk.subst(S2, e) for e in b4.sysF(b4.cOne, b4.cOne)]; gCE = gk.subst(S2, b4.gCE); t1, t2, u = [mp.mpf(pc[t]) / SC for t in range(3)]
    m = [t1, t2, mp.mpf(A0) / SC + mp.mpf(A1) / SC * t1 + mp.mpf(A2) / SC * t2 + u]; Am, sols = b4.solve_all(m, 1, 1, 15); slopes = [[gk.slope3(F[i], 4 + j, 8) for j in range(4)] for i in range(4)]; Ds = []
    for y in sols:
        J = mp.matrix(4, 4); Fm = mp.matrix(4, 3); Fp = mp.matrix(4, 4); a1, a2 = mp.mpf(A1) / SC, mp.mpf(A2) / SC
        for i in range(4):
            for j in range(4): J[i, j] = (2 * y[i] if i == j else 0) - Am[i, j]
        Fm[0, 0], Fm[0, 1], Fm[0, 2] = -y[1], -y[2], -y[3]; Fm[1, 1], Fm[1, 2] = -y[2], -y[3]; Fm[2, 0], Fm[2, 2] = -y[1], -y[3]; Fm[3, 0], Fm[3, 1] = -y[1], -y[2]
        for i in range(4): Fp[i, 0] = Fm[i, 0] + a1 * Fm[i, 2]; Fp[i, 1] = Fm[i, 1] + a2 * Fm[i, 2]; Fp[i, 2] = Fm[i, 2]; Fp[i, 3] = 0
        dy = -(mp.inverse(J) * Fp); r = lambda x: int(mp.nint(SC * x))
        V = [[r(mp.re(dy[j, t])) for t in range(4)] for j in range(4)] + [[r(mp.im(dy[j, t])) for t in range(4)] for j in range(4)]; M = mp.inverse(b4.realify(J)); Y = [[r(M[a, c]) for c in range(8)] for a in range(8)]
        D = {'k': 4, 'n': 4, 'F': F, 'pc': list(pc), 'h': list(h), 'cR': [r(mp.re(y[j])) for j in range(4)], 'cI': [r(mp.im(y[j])) for j in range(4)], 'V': V, 'rR': [1] * 4, 'rI': [1] * 4, 'Y': Y}
        _, _, rad = gk.tune(D, slopes=slopes); D['rR'], D['rI'] = rad[:4], rad[4:]; good = gk.kcheckA(D, slopes=slopes)[0]; Z = gk.zinv(D); good = good and gk.zinvOK(D, Z)[0]
        ay = [abs(complex(y[j])) for j in range(4)]; jn = max(range(4), key=lambda j: ay[j]); g = y[0] ** 3 + m[0] * y[1] ** 3 + m[1] * y[2] ** 3 + m[2] * y[3] ** 3; c = mp.conj(g) / abs(g)
        k = (r(mp.re(c)), r(mp.im(c))); assert good and b4.nzA(D, jn) and gk.posA(D, b4.mul(b4.cst(*k), gCE))[0]; D.update({'Z': Z, 'jn': jn, 'kill': k}); Ds.append(D)
    assert len(Ds) == 15; li = lambda xs: '[' + ', '.join('(%d)' % x for x in xs) + ']'; ll = lambda R: '[' + ', '.join(li(x) for x in R) + ']'
    return ',\n'.join('  { cR := %s, cI := %s,\n    V := %s,\n    rR := %s, rI := %s,\n    Y := %s,\n    Z := %s,\n    jn := %d, kill := .g (%d) (%d) }' % (
        li(D['cR']), li(D['cI']), ll([x[:4] for x in D['V']]), li(D['rR']), li(D['rI']), ll(D['Y']), ll(D['Z']), D['jn'], *D['kill']) for D in Ds)


def g40(k):
    """2^(k/8) at the scale 2^40, rounded to 28 binary places"""
    from decimal import Decimal, getcontext
    getcontext().prec = 60; return int((Decimal(2) ** (Decimal(k) / Decimal(8)) * (2 ** 28)).to_integral_value()) * (2 ** 12)


def text(row, records=census):
    f = row.split(' '); name, ver, P, A, t, lay = f[:6]; own = lay[-1:] == '+'; A = A.split(','); aff = '(%s) (%s) (%s)' % tuple(A); t1, t2, w1, w2 = t.split(','); ls = [x.split(':') for x in lay.rstrip('+').split(';')]
    ns = 'R1EW1.GF.' + name; li = lambda *x: '[' + ', '.join('(%s)' % y for y in x) + ']'
    box = lambda l: (li(t1, t2, l[2], S3[0]), li(w1, w2, l[3], S3[1])); rec = lambda l: records([int(x) for x in A], [int(x) for x in (t1, t2, l[2], S3[0])], [int(x) for x in (w1, w2, l[3], S3[1])])
    span = lambda l: '[%d, %d]' % (int(l[2]) - int(l[3]), int(l[2]) + int(l[3]))
    if len(f) == 6:
        l = ls[0]
        return '\n'.join(['import P1B4H1.CertP', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '',
                          '/-! %s (r1EndWin1 py/r1_gapfill_emit_v%s.py, template p1clsB4h1 py/sheet/uext_emit_v3.py): class-11 FULL census (CertP, g-only kills) on the thin u-box %s / 2^80 that bridges the gap between layers %s and %s of S_0 END piece %s (third mass aff %s %s %s). -/' % (ns, ver, span(l), l[0], l[1], P, *A),
                          '', 'namespace ' + ns, '', 'open P1CN.B4 P1CN.B4.Cert HA1.GK P1B4H1.CP', '', 'noncomputable def pc : List Int := ' + box(l)[0], 'noncomputable def h : List Int := ' + box(l)[1], '',
                          'noncomputable def recs : List Rec := [', rec(l), '  ]', '', 'theorem ok : certOKP cOne cOne (aff %s) pc h recs = true := by decide +kernel' % aff, '', 'end ' + ns, '', '#print axioms %s.ok' % ns]) + '\n'
    sig, M, keys, where = f[6:10]; sig = [int(x) for x in sig.split(',')]; inv = [sig.index(i) for i in range(4)]; keys = keys.split(','); kind, *w = where.split(':'); n = len(ls); E = ns[:-2]; dlt = '((1 : ℝ) / 1)'
    mods = sorted(set(w[0].split(','))) if kind == 'R' else [w[0]]; ref = (lambda k, x: '%s_L%d.%s' % (E, k, x)) if own else (lambda k, x: '%s%d' % (x, k)); ext = name[:-2]
    L = ['import P1B4H1.S0Root'] + (['import %s_L%d' % (E, k) for k in range(n)] if own else ['import P1B4H1.CertP']) + ['import ' + x for x in mods] + ['', 'set_option autoImplicit false', 'set_option maxHeartbeats 0', 'set_option maxRecDepth 100000', '',
        '/-! %s (r1EndWin1 py/r1_gapfill_emit_v%s.py, template p1clsB4h1 py/sheet/uext_emit_v3.py): GAP-FILLER outer-only piece %s of S_0 END piece %s: %d thin class-11 FULL-census u-layers, each bridging one gap between consecutive closed layers of %s (margin %s / 2^80 on each side); '
        'roots (= the roots of %s): %s; endOK_out (EMPTY tube) from RootOK root modules (light filler: no hface_out). -/' % (ns, ver, ext, P, n, P, M, P, ' '.join(keys)), '', 'namespace ' + ns, '',
        'open P1B4H1 HA1.GK P1CN.B4 P1CN.B4.Cert U1H2.TGen C143CORNR.NK.U0PParam P1B4H1.SK P1B4H1.SK13 P1B4H1.FL P1B4H1.CP P1B4H1.S0E P1B4H1.S0P P1B4H1.S0O P1B4H1.S0R2 P1B4H1.S0RT', '',
        'def σE : Equiv.Perm (Fin 4) := ⟨![%d, %d, %d, %d], ![%d, %d, %d, %d], by intro x; fin_cases x <;> rfl, by intro x; fin_cases x <;> rfl⟩' % (*sig, *inv), '']
    if kind == 'R':
        q = [[int(x) for x in k.split('_')] for k in keys]; vec = lambda d: ', '.join('![%s]' % ', '.join(str(g40(x + d)) for x in k) for k in q)
        L += ['def rlo : Fin %d → (Fin 3 → ℤ) := ![%s]' % (len(q), vec(0)), 'def rhi : Fin %d → (Fin 3 → ℤ) := ![%s]' % (len(q), vec(1)), '', 'theorem hrl : ∀ r, rLowOK2 (rlo r) (1) (1) = true := by decide +kernel', '']
    else: L += ['abbrev rlo := %s.rlo' % w[1], 'abbrev rhi := %s.rhi' % w[1], '']
    if not own:
        for k, l in enumerate(ls):
            L += ['/-- gap layer %d (between %s and %s), class-11 FULL census on the thin u-box %s / 2^80 -/' % (k, l[0], l[1], span(l)), 'noncomputable def pc%d : List Int := %s' % (k, box(l)[0]), 'noncomputable def h%d : List Int := %s' % (k, box(l)[1]),
                  'noncomputable def recs%d : List Rec := [' % k, rec(l), '  ]', 'theorem ok%d : certOKP cOne cOne (aff %s) pc%d h%d recs%d = true := by decide +kernel' % (k, aff, k, k, k), '']
    L += ['noncomputable def %s : Fin %d → List %s := ![%s]' % (x, n, T, ', '.join(ref(k, y) for k in range(n))) for x, T, y in (('pcO', 'Int', 'pc'), ('hO', 'Int', 'h'), ('rsO', 'Rec', 'recs'))]
    L += ['', 'theorem hkO : ∀ i, certOKP cOne cOne (aff %s) (pcO i) (hO i) (rsO i) = true := by' % aff, '  intro i; fin_cases i'] + ['  · exact ' + ref(k, 'ok') for k in range(n)]
    L += ['theorem hlenO : ∀ i, 15 ≤ (rsO i).length := by intro i; fin_cases i <;> decide +kernel', 'theorem hpc3O : ∀ i, (pcO i).getD 3 0 = S3C := by intro i; fin_cases i <;> decide +kernel',
          'theorem hh3O : ∀ i, (hO i).getD 3 0 = S3H := by intro i; fin_cases i <;> decide +kernel', '']
    if kind == 'R': L += ['theorem hT : ∀ r, RootOK (rlo r) (rhi r) := by', '  intro r', '  fin_cases r'] + ['  · exact ⟨%s.root_C1w, %s.root_Cw1, %s.root_Cww, %s.root_Cww2⟩' % (x, x, x, x) for x in w[0].split(',')]
    L.append('')
    if kind in 'YK': L += ['theorem hbo : ∀ i, P1B4MIX1.CC.boxInU (pcO i) (hO i) %s.pcU %s.hU = true := by' % (w[2], w[2]), '  intro i; fin_cases i <;> decide', '']
    if kind == 'K': return '\n'.join(L) + '\n' + END[name]
    L += ['/-- **the gap-filler piece, EMPTY tube** -/', 'theorem endOK_out : EndOK (MOutR2 σE %s %s pcO hO rlo rhi) ∅ :=' % (dlt, aff),
          '  %s σE %s (by norm_num) (by norm_num) (1) (1) (by norm_num) (by norm_num) %s' % ('P1B4MIX1.EG.endOK_outR2N' if kind == 'Y' else 'endOK_outRT', dlt, aff),
          '    pcO hO rsO hkO hlenO hpc3O hh3O rlo rhi ' + {'R': 'hrl hT', 'G': '%s.hrl %s.hT' % (w[-1], w[0]), 'Y': '%s.hrl %s.pcU %s.hU hbo %s.hOth' % (w[min(1, len(w) - 1)], w[-1], w[-1], w[0])}[kind], '', 'end ' + ns, '', '#print axioms %s.endOK_out' % ns, '']
    return '\n'.join(L)


def read_ends(data):
    for f in os.listdir(data + '/ends'): END[f[:-4]] = open(data + '/ends/' + f, encoding='utf-8', newline='\n').read()


def main():
    data, module, out = sys.argv[1:4]; name = module.split('.')[-1]
    read_ends(data)
    with lzma.open(data + '/layers.txt.xz', 'rt') as f:
        for l in f:
            if l.startswith(name + ' '):
                p = os.path.join(out, *module.split('.')) + '.lean'; os.makedirs(os.path.dirname(p), exist_ok=True)
                with open(p, 'w', encoding='utf-8', newline='\n') as g: g.write(text(l.rstrip('\n')))
                return
    sys.exit('no such module: ' + module)


if __name__ == '__main__': main()
