"""write_one.py MODULE OUT            writes the Lean text of one module to OUT/<path>.lean
write_one.py --list FILE OUT PROCS  the same for every module named in FILE (one a line), PROCS processes

Module names:  FarPoleP1.<box>_<class>  with the class 11, 1w, w1, ww or ww2.
  FarPoleP1.PO.<box>_<class>   the eight pole roots of a box that may reach down to p = 0      (pole_only_emit.py)
  FarPoleP1.FB.<box>_<class>   all roots of a box away from p = 0                              (pole_emit.py)
  FarPoleP1.FE.<box>_<class>   out of the text of FB.<box>_<class>: which records can be zero  (edge_text below)
data/boxes.tsv   box, p0, p1, K0, K1, eta0, eta1 (fractions)
data/orders.tsv  module and the order in which the finished records stand in our file, where it is not the order that the sorting gives here.
                 Two roots that are mirror images of each other have equal keys; which comes first is a matter of the last rounding.
data/texts/      the few files that this program does not give back byte for byte, as they are"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.dont_write_bytecode = True
DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
CLASS = {'11': ('1', '1', 'cOne', 'cOne'), 'ww': ('om', 'om', 'cOm', 'cOm'), 'ww2': ('om', 'om ^ 2', 'cOm', 'cOm2')}
_t = {}


def table(name):
    if name not in _t:
        p = os.path.join(DATA, name)
        _t[name] = {l.split('\t', 1)[0]: l.rstrip('\n').split('\t')[1:] for l in open(p, encoding='utf-8')} if os.path.exists(p) else {}
    return _t[name]


def pick(L, p):
    return [L[int(i)] for i in p]


def reorder(d, code, M, P, A, RR, RC, CR, RZ=None, ZR=None):
    """code: letters A, M, P, each followed by a permutation, for instance A012345.M1032.P0123"""
    q = {w[0]: w[1:] for w in code.split('.')}
    d, s = dict(d), dict(d['seps'])
    m, p = q.get('M', range(len(d[M]))), q.get('P', range(len(d[P])))
    if A and 'A' in q:
        d[A] = pick(d[A], q['A'])
    d[M], d[P] = pick(d[M], m), pick(d[P], p)
    s[RR] = [pick(r, p) for r in pick(s[RR], m)]
    s[RC], s[CR] = pick(s[RC], m), [pick(r, p) for r in s[CR]]
    if RZ:
        s[RZ], s[ZR] = pick(s[RZ], m), [pick(r, p) for r in s[ZR]]
    d['seps'] = s
    return d


def edge_text(fb, cn, text, form='v2'):
    """FarPoleP1.FE.<box>: the theorem censusX of the box file, restated with the numbers of the records that may be zero."""
    rest = fb[len('FarPoleP1.FB.'):]
    av, bv, A, B = CLASS[cn]
    L = text.split('\n')
    o = ['import FarPoleP1.FoldEscAtV1', 'import ' + fb, '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '']
    w = fb[0].lower() + fb[1:].split('.')[0]
    if form == 'v2':
        o += ['/-! # FarPoleP1.FE.%s (%s escat_gen_v2): escaper enumeration (FarPoleP1.FoldEscAtV1.classEscAt_poleFX2_box) for class %s' % (rest, w, cn),
              'escaper box module %s. Theorem: %s.escAt. -/' % (fb, fb)]
    else:
        o += ['/-! # FarPoleP1.FE.%s (%s escat_gen_v1): escaper enumeration (FarPoleP1.FoldEscAtV1.classEscAt_poleFX2_box) for the' % (rest, w),
              'class-11 escaper box module %s: every nonzero class-11 solution with gE = 0 at a box point lies in the Krawczyk box of' % fb,
              'an escaper P record of that module, named by index (escAtP). Theorem: %s.escAt. -/' % fb]
    o += ['', 'namespace ' + fb, '', next(l for l in L if l.startswith('open ')) + ' FarPoleE1.Gen', '']
    on = False
    for l in L:
        if l.startswith('theorem censusX '):
            on = True
        if on and l.startswith('theorem censusReg '):
            break
        if not on or l.startswith('      (RegY y ∨ ∃ j : Fin 4, 16'):
            continue
        if l.startswith('theorem censusX '):
            l = 'theorem escAt ' + l[len('theorem censusX '):]
        elif l.startswith('    ∀ y : Fin 4 → ℂ, y ≠ 0 → (∀ i, y i ^ 2 = linZ'):
            l = '    ClassEscAt (ofR ![p ^ 2, p ^ 2 * (1 - p * K), p ^ 3 * η]) (%s) (%s) (escAtP %s %s pcP hP recsM recsP p K η) :=' % (av, bv, A, B)
        else:
            l = l.replace('classCensusX_poleFX2_box', 'classEscAt_poleFX2_box', 1)
        o.append(l)
    o += ['end ' + fb, '', '#print axioms %s.escAt' % fb]
    return '\n'.join(o) + '\n'


def text_of(mod):
    kept = os.path.join(DATA, 'texts', *mod.split('.')) + '.lean'
    if os.path.exists(kept):
        return open(kept, encoding='utf-8').read()
    head, kind, rest = mod.split('.', 2)
    if kind == 'FE':
        fb = '%s.FB.%s' % (head, rest)
        return edge_text(fb, rest.rsplit('_', 1)[1], text_of(fb), 'v1' if mod in table('edge_v1.tsv') else 'v2')
    stem, cn = rest.rsplit('_', 1)
    box = table('boxes.tsv')[kind + '.' + stem]
    code = table('orders.tsv').get(mod)
    if kind == 'PO':
        import pole_only_emit as po
        ok, d, notes, info = po.build_ponly_z(box, cn, 0.35, ww_curve=True, jitter=True)
        if not ok:
            raise SystemExit('no certificate for %s: %s' % (mod, notes[:3]))
        if code:
            d = reorder(d, code[0], 'RM', 'RP', None, 'sRR', 'sRC', 'sCR', 'sRZ', 'sZR')
        return po.lean_text(mod, box, cn, d)
    import pole_emit as pe
    ok, d, notes, info = pe.build(box, cn, 0.35, ww_curve=True)
    if not ok:
        raise SystemExit('no certificate for %s: %s' % (mod, notes[:3]))
    if code:
        d = reorder(d, code[0], 'M', 'P', 'A', 'RR', 'RC', 'CR')
    return pe.lean_module(mod, cn, box, d)


def write(job):
    mod, out = job
    p = os.path.join(out, *mod.split('.')) + '.lean'
    t = text_of(mod)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'w', encoding='utf-8') as f:
        f.write(t)
    return mod


if __name__ == '__main__':
    if sys.argv[1] == '--list':
        from multiprocessing import Pool
        jobs = [(l.strip(), sys.argv[3]) for l in open(sys.argv[2]) if l.strip()]
        with Pool(int(sys.argv[4])) as pool:
            for n, m in enumerate(pool.imap_unordered(write, jobs, chunksize=1), 1):
                if n % 1000 == 0:
                    print(n, 'of', len(jobs), flush=True)
        print('written', len(jobs))
    else:
        write((sys.argv[1], sys.argv[2]))
