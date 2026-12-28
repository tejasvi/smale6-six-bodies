"""wrappers.py: the text of a module <family>.<root>.W: for every leaf of the root the theorem that its certificate gives,
once about the point (census_, esc_ ..) and once over the exact box of the leaf (leaf_, escleaf_ ..).  No arithmetic but the boxes."""
CLASSES = {'C11': ('1', '1', "tone_mem' u0 u1 u2", "tone_mem' u0 u1 u2"), 'C1w': ('1', 'om', "tone_mem' u0 u1 u2", 'omT_mem u0 u1 u2'),
           'Cw1': ('om', '1', 'omT_mem u0 u1 u2', "tone_mem' u0 u1 u2"), 'Cww': ('om', 'om', 'omT_mem u0 u1 u2', 'omT_mem u0 u1 u2'),
           'Cww2': ('om', 'om ^ 2', 'omT_mem u0 u1 u2', 'om2T_mem u0 u1 u2')}
KITS = {3: ['CensusCl', 'TreeForm', 'EscT'], 4: ['CensusCl', 'CensusClK', 'TreeForm', 'EscT'], 5: ['CensusCl', 'CensusClK', 'TreeForm', 'EscT', 'EscTL'],
        6: ['CensusCl', 'CensusClK', 'TreeForm', 'EscT', 'EscTL', 'EscTLP'], 7: ['CensusCl', 'CensusClK', 'TreeForm', 'EscT', 'EscTL', 'EscTLP', 'EscTLK']}
# kinds of leaves: g all records killed by g, o ordinary, p with pair records, e one escaper, L several escapers, P escaper pairs, K killed pairs
ESCAPERS = {'e': ('esc', 'escCensus_of_certTE', '{m}.recsK {m}.resc', '(BescT {m}.pc {m}.h {m}.resc ρ)'), 'L': ('escL', 'escCensus_of_certTEL', '{m}.recsK {m}.rescs', '(BescL {m}.pc {m}.h {m}.rescs ρ)'),
            'P': ('escP', 'escCensus_of_certTELP', '{m}.recsK {m}.rescs {m}.ps', '(BescL {m}.pc {m}.h ({m}.rescs ++ {m}.ps.map recOfPair) ρ)'),
            'K': ('escK', 'escCensus_of_certTELK', '{m}.recsK {m}.rescs {m}.ps', '(BescL {m}.pc {m}.h {m}.rescs ρ)')}


def vec(v):
    return '![%d, %d, %d]' % tuple(v)


def leaf_items(cls, path, kind, m, lo, hi, kit):
    """the theorems of one leaf; m = the name space of its certificate"""
    a, b, ma, mb = CLASSES[cls]
    tag, vlo, vhi = '%s_L%s' % (cls, path), vec(lo), vec(hi)
    length = '(Or.inr ⟨by decide, rfl, rfl⟩)' if cls == 'Cww2' else '(Or.inl (by decide))'
    mem = '(fun u0 u1 u2 => ⟨%s, %s⟩)' % (ma, mb)
    near = ['    (hρ : ∀ t : Fin 3, |ρ t - ((%s.pc.getD t 0 : Int) : ℝ) / ((SC : Int) : ℝ)| ≤' % m, '      ((%s.h.getD t 0 : Int) : ℝ) / ((SC : Int) : ℝ)) :' % m]
    inbox = '    (∀ t, (((%s : Fin 3 → ℤ) t : ℝ) / 1099511627776) ≤ ρ t ∧ ρ t ≤ (((%s : Fin 3 → ℤ) t : ℝ) / 1099511627776)) →' % (vlo, vhi)
    from_box = 'hrho_of_inZ %s %s %s.pc %s.h (by decide) (by decide) ρ hz' % (vlo, vhi, m, m)
    head = lambda name: 'theorem %s_%s (ρ : Fin 3 → ℝ) (hpos : ∀ t, 0 < ρ t)' % (name, tag)
    over = lambda name, says, by: ['theorem %s_%s : ∀ ρ : Fin 3 → ℝ,' % (name, tag), inbox, '    (∀ t, 0 < ρ t) → %s :=' % says, '  fun ρ hz hpos => %s_%s ρ hpos (%s)' % (by, tag, from_box), '']
    if kind in ESCAPERS:
        name, lemma, data, where = ESCAPERS[kind]
        says = 'EscNGT (ofR ρ) %s (%s) %s' % (a, b, where.format(m=m))
        return [head(name)] + near + ['    %s :=' % says, '  %s %s (%s) %s.C %s.G %s.pc %s.h %s %s %s.cert' % (lemma, a, b, m, m, m, m, data.format(m=m), mem, m), '    %s ρ hpos hρ' % length, ''] + over(name + 'leaf', says, name)
    says = 'ClassCensus (ofR ρ) %s (%s)' % (a, b)
    if kind == 'p':
        by = ['  classCensus_of_certCl %s (%s) %s.C %s.G %s.pc %s.h %s.recs %s.p %s %s.cert' % (a, b, m, m, m, m, m, m, mem, m), '    (by decide) ρ hpos hρ', ''] if kit == 3 else \
             ['  classCensus_of_certClK %s (%s) %s.C %s.G %s.pc %s.h %s.recs %s.ps %s %s.cert' % (a, b, m, m, m, m, m, m, mem, m), '    %s ρ hpos hρ' % length, '']
        return [head('census')] + near + ['    %s :=' % says] + by + over('leaf', says, 'census')
    out = [head('census')] + near + ['    %s :=' % says, '  classCensus_of_certT %s (%s) %s.C %s.G %s.pc %s.h %s.recs %s %s.cert' % (a, b, m, m, m, m, m, mem, m), '    %s ρ hpos hρ' % length, ''] + over('leaf', says, 'census')
    if kind == 'g':
        out += [head('censusAll')] + near + ['    ClassCensusAllT (ofR ρ) %s (%s) :=' % (a, b), '  classCensusAll_of_certT %s (%s) %s.C %s.G %s.pc %s.h %s.recs %s %s.cert %s.allg' % (a, b, m, m, m, m, m, mem, m, m), '    %s ρ hpos hρ' % length, '']
    return out


def text(name, root, leaves, kit, modules):
    """name = the module; leaves = (class, path, kind, name space, lo, hi) in the order of class and path; modules = the certificate modules that are imported"""
    out = ['import RWKB4T.%s' % x for x in KITS[kit]] + ['import %s' % x for x in modules] + ['', 'set_option autoImplicit false', '',
           '/-! %s (rwkill1 prod_dy_v4): Taylor class censuses and escaper certificates on the leaves of root %s (exact dyadic boxes). -/' % (name, list(root)), '', 'namespace %s' % name, '', 'open RWKB4T P1CN.B4', '']
    for cls, path, kind, m, lo, hi in leaves:
        out += leaf_items(cls, path, kind, m, lo, hi, kit)
    return '\n'.join(out + ['end %s' % name, ''])
