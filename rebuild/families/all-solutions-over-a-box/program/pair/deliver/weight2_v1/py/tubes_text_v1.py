import pairkit_v1 as PK
import tubes_v1 as TB
import light_rec_v3 as LR
import split_kill_v1 as SK
hx, pr = PK.hx, PK.pr


def z(x):
    return '(%d)' % x if abs(x) < 1 << 60 else '(%snat_lit 0x%x%s : Int)' % ('-(' if x < 0 else '', abs(x), ')' if x < 0 else '')


def zi(x):
    pass
    return '(Int.ofNat (nat_lit %d))' % x if x >= 0 else '(Int.negSucc (nat_lit %d))' % (-x - 1)


def tree(t):
    return '.out' if t[0] == 'out' else '(.tube %d)' % t[1] if t[0] == 'tube' else '(.cut %s)' % ' '.join(tree(x) if x[0] != 'out' else '.out' for x in t[1:])


def light_region(cm, C, T):
    P, v, D0, e, x = TB.data(C)
    c = cm + '.C0.'
    return ['namespace W', 'noncomputable def B : List Nat := [%s]' % ', '.join(hx(v[j][4] + v[j][5]) for j in range(2, 6)),
            'noncomputable def sq : List (Int × Int × Nat) := [%s]' % ',\n  '.join('(%s, %s, %s)' % (zi(t['a']), zi(t['b']), hx(t['s'])) for t in T['tubes']),
            'noncomputable def tr : NPNP.QT := %s' % tree(T['tree']),
            'theorem fm : NPNP.formN 12 %sparSt %scenSt = true := by decide +kernel' % (c, c),
            'theorem sz : NPNP.sizeOK %d %d %scenSt %srinN B = true := by decide +kernel' % (C['DC'], C['wd'], c, c),
            'theorem rg : NPNP.regOK %d %d %scenSt %srinN %s %s (%s) (%s) (%s) sq tr = true := by decide +kernel' % (C['DC'], C['wd'], c, c, zi(D0[0]), zi(D0[1]), hx(e[0]), hx(e[1]), hx(T['s0'])),
            'end W', '']


def light_tubes(cm, wm, C, T, i0, i1, key, ph, kn):
    c, L = cm + '.C0.', []
    for i in range(i0, i1):
        t = T['tubes'][i]
        C7, kc = t['C7'], kn.index(t['kill'])
        L += ['namespace T%d' % i,
              'noncomputable def st : List (List (Nat × Nat)) := [%s]' % ', '.join('[%s]' % pr(st[0]) for st in C7['cen_st']),
              'noncomputable def rd : List Nat := [%s]' % ', '.join(hx(x) for x in C7['rinN']),
              'noncomputable def r : KT4L.Rec := ⟨nat_lit 0x%x, nat_lit 0x%x, [%s], []⟩' % (t['P'], t['h'], ',\n  '.join('nat_lit 0x%x' % u for u in t['U'])),
              'noncomputable def b : Nat := nat_lit 0x%x' % LR.pack_rect(t['rect']),
              'theorem tk : NPNP.tubeOK %d %d %scenSt %srinN %s.W.B (%s.W.sq.getD %d (0, 0, 0)) st rd = true := by decide +kernel' % (C['DC'], C['wd'], c, c, wm, wm, i),
              'theorem cv : PKL.convOK K%d %d %d %spcs (List.replicate 7 []) st rd r = true := by decide +kernel' % (C['LR'], C['DC'], C['wd'], c)]
        if t['parts'] == 1:
            L += ['theorem ts : PKL.tstA %s r [KT4X.kill %s %d, %s] b = true := by decide +kernel' % (key, key, kc, ph)]
        else:
            L += [SK.text(t['DC'], t['tree'], 'p', 0), 'theorem ts : KT4S.tstS %s r (KT4X.kill %s %d) p b = true := by decide +kernel' % (key, key, kc),
                  'theorem tsP : PKL.tstA %s r [%s] b = true := by decide +kernel' % (key, ph)]
        L += ['end T%d' % i, '']
    return L


def cases(m, f, ind='  '):
    return [ind + '| ⟨%d, _⟩ => %s' % (i, f(i)) for i in range(m)] + [ind + '| ⟨n + %d, h⟩ => absurd h (by omega)' % m]


def heavy_pair(cm, wm, tm, C, T, key, link, ch, ph, kn):
    pass
    m, c = len(T['tubes']), cm + '.C0.'
    L = PK.heavy_tube(0, ch, cm, C)
    lst = lambda s: '[%s]' % ', '.join('%s.%s' % (tm(i), s) for i in range(m))
    L += ['noncomputable def recL : List KT4L.Rec := %s' % lst('r'), 'noncomputable def rcL : List ℕ := %s' % lst('b'),
          'noncomputable def stL : List (List (List (Nat × Nat))) := %s' % lst('st'), 'noncomputable def rdL : List (List Nat) := %s' % lst('rd'),
          'noncomputable def kcL : List ℕ := [%s]' % ', '.join(str(kn.index(t['kill'])) for t in T['tubes']),
          'noncomputable def rec : Fin %d → KT4L.Rec := fun i => recL.getD i.val %s.r' % (m, tm(0)),
          'noncomputable def stF : Fin %d → List (List (Nat × Nat)) := fun i => stL.getD i.val []' % m, 'noncomputable def rdF : Fin %d → List Nat := fun i => rdL.getD i.val []' % m,
          'noncomputable def kcF : Fin %d → ℕ := fun i => kcL.getD i.val 0' % m,
          'noncomputable def esF : Fin %d → List KT4L.LE := fun i => [KT4X.kill %s (kcF i), %s]' % (m, key, ph), '',
          'theorem tkA : ∀ i : Fin %d, NPNP.tubeOK %d %d %scenSt %srinN %s.W.B (%s.W.sq.getD i.val (0, 0, 0)) (stF i) (rdF i) = true :=' % (m, C['DC'], C['wd'], c, c, wm, wm), '  fun i => match i with']
    L += cases(m, lambda i: tm(i) + '.tk')
    L += ['', 'theorem cvA : ∀ i : Fin %d, PKL.convOK K%d %d %d %spcs (List.replicate 7 []) (stF i) (rdF i) (rec i) = true :=' % (m, C['LR'], C['DC'], C['wd'], c), '  fun i => match i with']
    L += cases(m, lambda i: tm(i) + '.cv')
    L += ['', 'theorem TA : ∀ i : Fin %d, PKL.Tst %s (rec i) (esF i) (rcL.getD i.val 0) :=' % (m, key), '  fun i => match i with']
    L += cases(m, lambda i: 'PKL.tstA_facts %s.ts' % tm(i) if T['tubes'][i]['parts'] == 1 else 'NPNP.tst_append (KT4S.tstS_facts %s.ts) (PKL.tstA_facts %s.tsP)' % (tm(i), tm(i)))
    L += ['', '/-- **at every parameter point of the box a pair of the light key whose zeros lie in the tubes** -/',
          'theorem hpair : ∀ x : ℕ → ℝ, (∀ i : Fin %d, HA1.GK.qOK (KT4B.toD %s (rec i)).k (KT4B.toD %s (rec i)).h (NPNP.qX %s (rec i) x)) → ∃ X : ℕ → ℂ, NPNP.PairAtX %s rec x X :=' % (m, key, key, key, key),
          '  NPNP.tubes_pair %s K%d_lok rfl %s.rows12 htube0 %s.W.fm %s.W.sz %s.W.rg rfl ⟨0, by decide⟩ stF rdF (List.replicate 7 []) rec tkA cvA' % (key, C['LR'], link, wm, wm, wm), '']
    return L
