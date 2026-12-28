"""The Lean text of one file: certificates with their numbers, the record above each, and its closing test"""
from certificate import N
from records import of_certificate, parts

CHARTS = ['PFcP', 'PFcM', 'PFdP', 'PFdM', 'PFe', 'PFf', 'PFaPP', 'PFaMM', 'PFbPP', 'PFbMM', 'PFeB2', 'PoleG1P', 'PoleG1M']
FAMILY = [0, 0, 1, 1, 0, 0, 2, 2, 3, 3, 0, 0, 0]


def keys_of(chart, letter):
    """the name of the list of closing tests of a chart; letter: W or C, the module that has it for the two pole charts (47 pieces use the older one, C)"""
    a = CHARTS.index(chart)
    return 'NPAP1L.KeyF4.k%d' % a if a < 11 else 'KTPO.Key%s.k%s' % (letter, 'PM'[a - 11])


def number(x):
    return 'nat_lit 0x%x' % x if x > 1 << 60 else str(x)


def pair(p):
    return '[(%s, %s)]' % (number(p[0]), number(p[1]))


def head(module, chart, class_number, zero_number, letter):
    piece = module.rsplit('.', 1)[0]
    keys = keys_of(chart, letter).rsplit('.', 1)[0]
    lines = ['import PKL.CertF', 'import PKL.RecL', 'import KT4S.SplitL', 'import KTPC.Ch' + chart, 'import KTPC.Ch%sJ' % chart, 'import ' + keys, 'import %s.LU' % piece, 'import %s.CD' % piece, '',
             'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '',
             '/-! # %s: class %d (%s %d): whole-box certificates and records above them -/' % (module, class_number, chart, zero_number), '', 'namespace ' + module, 'open MixTM5 MixTMKitsW192', '']
    return '\n'.join(lines) + '\n'


def certificate_text(C, j, chart):
    dc, dy, lr, lm = C['degrees']
    poly = lambda q: '[%s]' % ', '.join('((%d, %d, %d), (%d))' % (t[0], t[1], t[2], c) for t, c in q)
    ch = 'KTPC.Ch' + chart
    return '\n'.join([
        'namespace C%d' % j,
        'noncomputable def radN : List Nat := [%s]' % ', '.join(map(number, C['radii'])),
        'noncomputable def rinN : List Nat := [%s]' % ', '.join(map(number, C['inner'])),
        'noncomputable def pcs : List (List ((Nat × Nat × Nat) × Int)) := [%s]' % ', '.join(map(poly, C['parameters'])),
        'noncomputable def parSt : List (List (Nat × Nat)) := [%s]' % ', '.join(['[]'] * N),
        'noncomputable def lamSt : List (List (Nat × Nat)) := []',
        'noncomputable def cenSt : List (List (Nat × Nat)) := [%s]' % ',\n  '.join(map(pair, C['centre'])),
        'noncomputable def ySt : List (List (List (Nat × Nat))) := [%s]' % ',\n  '.join('[%s]' % ', '.join(map(pair, row)) for row in C['inverse']),
        'theorem ok : PKL.Fast.certOKF K%d K%d 10 6 96 (monos %d) (monos %d) pcs parSt lamSt cenSt ySt radN rinN %d %s.body %s.outB %sJ.prog2 %sJ.out2 = true := by decide +kernel' % (lr, lm, dc, dy, N, ch, ch, ch, ch),
        'end C%d' % j]) + '\n\n'


def closing_text(C, j, module, chart, letter, rectangle, test, name, margin, cuts):
    """the record r<j>, the check cv<j> that it holds the certificate, and the closing test ts<j>, on the whole box or on parts of it"""
    piece, K, record = module.rsplit('.', 1)[0], keys_of(chart, letter), of_certificate(C)
    region, phase = '%s.CD.%s' % (piece, rectangle), '%s.LU.ph%d' % (piece, FAMILY[CHARTS.index(chart)])
    remark = '' if margin is None else ' ' + margin
    t = 'noncomputable def r%d : KT4L.Rec := %s\n' % (j, record.text())
    t += 'theorem cv%d : PKL.convOK K%d %d 96 C%d.pcs C%d.parSt C%d.cenSt C%d.rinN r%d = true := by decide +kernel\n' % (j, C['degrees'][2], C['degrees'][0], j, j, j, j, j)
    if cuts == 0:
        return t + 'theorem ts%d : PKL.tstA %s r%d [KT4X.kill %s %d, %s] %s = true := by decide +kernel   -- %s%s\n\n' % (j, K, j, K, test, phase, region, name, remark)
    small, tree = parts(record, cuts)
    for i, p in enumerate(small):
        t += 'noncomputable def p%d_%d : KT4L.Rec := %s\n' % (j, i, p.text())
    t += 'noncomputable def pt%d : KT4S.PT := %s\n\n' % (j, tree.replace('{name}', 'p%d_' % j))
    t += 'theorem ts%d : KT4S.tstS %s r%d (KT4X.kill %s %d) pt%d %s = true := by decide +kernel   -- %s %d parts%s\n' % (j, K, j, K, test, j, region, name, len(small), remark)
    return t + 'theorem td%d : PKL.tstA %s r%d [%s] %s = true := by decide +kernel\n\n' % (j, K, j, phase, region)


def end(module):
    return 'end %s\n' % module
