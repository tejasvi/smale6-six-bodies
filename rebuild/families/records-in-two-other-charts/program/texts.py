"""The lines of a file N3BOwnUA from its line in data/records.tsv.xz and the numbers of its records.

A line holds the records of the file in their order, each as  cell__chart:tubes:codes:codes:crosses
  cell     k1_0_2_1 = part (0, 2, 1) of the box cut once in each direction;  chart  u2c1 (chart x) or u2v1, u2v2, u2v4 (chart v)
  tubes    the numbers of the solutions, each with a letter for the inequality that excludes it (S, R, T, K), in chart v a digit, its kind, and for K the bound
  codes    for each two tubes why they are disjoint, and why they stay so when the last three unknowns of one change their signs
  crosses  other records of the same cell with the codes for their tubes, or v if Lean finds the codes itself
A file that was too long was cut, in one of three ways: 'cut3 parts more blocks crosses SHA-256' stands for the file that joins the parts (way 3; SHA-256 of
the text before it was cut), 'split3' marks a part with records, 'after3' one with theorems about two records; then come the parts it imports, or -."""
import re


def out(k):
    return '(PTMCore1.KE.out %d)' % k


def conj(k):
    return '(PTMCore1.KE.conj %s)' % out(k)


def mul(*f):
    s = f[0]
    for g in f[1:]:
        s = '(PTMCore1.KE.mul %s %s)' % (s, g)
    return s


def kill(letter, bound):
    """the inequalities of one tube: Re or Im of a product of the numbers `out k` of the check, or a comparison of two products with the bound"""
    ge = 'PTMCore1.KA.ge %s 1'
    if letter in 'SR':
        a, b, c, d = (0, 2, 3, 4) if letter == 'S' else (15, 12, 13, 14)
        more = ['PTMCore1.KA.reNegS ' + mul(out(a), conj(1), out(b), conj(c), conj(d), out(5))]
    elif letter == 'T':
        more = ['PTMCore1.KA.imNe ' + mul(out(2), conj(3), conj(4), out(5))]
    else:
        more = ['PTMCore1.KA.ltQ %s %s 1 1 %s' % (mul(out(8), mul(out(12), out(5))), mul(out(9), mul(out(13), out(14))), bound), 'PTMCore1.KA.reNegS ' + out(11), ge % out(5), ge % out(13)]
    return '[%s]' % ', '.join([ge % out(6), ge % out(7)] + more)


WAY = {'1': 'npsHoles1 split_ns_v1.py', '2': 'npsOwn1 split_ns_v2.py', '3': 'npsOwn1 split_ns_v3.py'}
CHART = {'c': ('U2CL1.U2K2.UClsK', 'uc', 'U2CL1.U2K2.uclsKOK', 'uk_ok', 'U2CL1.U2K2.ukRecOK'), 'v': ('U2CL1.U2VF.VClsK', 'vc', 'U2CL1.U2VF.vclsKOK', 'vk_ok', 'U2CL1.U2VF.vkRecOK')}


def parsed(line):
    """(name, tubes, codes, codes, crosses) for each record of a line; tubes: (number, letter, kind)"""
    out = []
    for w in line.split():
        name, tubes, ws, wn, crosses = w.split(':')
        tubes = [re.fullmatch(r'(\d+)([SRTK])(\d?)\*?(\d*)', t).groups() for t in tubes.split(',')] if tubes else []
        out.append((name, tubes, ws.replace('+', ', '), wn.replace('+', ', '), [tuple(c.split('=')) for c in crosses.split(';') if c]))
    return out


def cross(unit, name, other, codes):
    a, b = (CHART[n.split('__u2')[1][0]][0] for n in (name, other))
    if codes == 'v':
        return ['noncomputable def xvu_%s : List Nat := N3B.Child.codesUV (ps.map %s.c) (%s.%s.ps.map %s.c)' % (other, a, unit, other, b),
                'theorem crossvu_%s : U2CL1.U2V.crossOKUV (ps.map %s.c) (%s.%s.ps.map %s.c) xvu_%s = true := by decide +kernel' % (other, a, unit, other, b, other)]
    return ['noncomputable def xu_%s : List Nat := [%s]' % (other, codes.replace('+', ', ')),
            'theorem crossu_%s : crossOK (ps.map %s.c) (%s.%s.ps.map %s.c) xu_%s = true := by decide +kernel' % (other, a, unit, other, b, other)]


def facts(unit, rec):
    """what is printed at the end for one record"""
    return ['%s.%s.%s_%s' % (unit, rec[0], 'crossvu' if codes == 'v' else 'crossu', other) for other, codes in rec[4]]


def record(unit, parent, rec, numbers):
    """numbers: the cell (six whole numbers), cn, hn, k, the root tube, and one list for each tube"""
    name, tubes, ws, wn, crosses = rec
    cls, cp, cok, ok, rok = CHART[name.split('__u2')[1][0]]
    cell, cn, hn, k, root, lists = numbers

    def row(v):
        return ', '.join('0x%x' % x for x in v)
    L = ['namespace %s.%s' % (unit, name), '', 'open D3PTM.N3B N3B.Child', '', 'noncomputable def bc : List Int := [%s]' % ', '.join(map(str, cell)),
         'noncomputable def rl : List Nat := [%s]' % row(root), 'noncomputable def cn : List Int := [%s]' % ', '.join(map(str, cn)),
         'noncomputable def hn : List Int := [%s]' % ', '.join(map(str, hn)), 'noncomputable def kk : Nat := %d' % k]
    for i, ((number, letter, kind, bound), q) in enumerate(zip(tubes, lists)):
        L += ['/-- class %s (%s) -/' % (number, 'V kind ' + kind if kind else 'u2N3K'), 'noncomputable def q%d : List Nat := [%s]' % (i, row(q)),
              'noncomputable def a%d : List PTMCore1.KA := %s' % (i, kill(letter, bound)),
              'noncomputable def t%d : PTMCore1.Tube := ⟨0, (decC q%d).cen, (decC q%d).rad, (decC q%d).Y, [], a%d, []⟩' % (i, i, i, i, i),
              'noncomputable def p%d : %s := ⟨(decC q%d).eR, (decC q%d).eC, t%d, %s⟩' % (i, cls, i, i, i, kind or 'false')]
    n = len(tubes)
    L += ['noncomputable def ps : List %s := [%s]' % (cls, ', '.join('p%d' % i for i in range(n))), 'noncomputable def ws : List Nat := [%s]' % ws,
          'noncomputable def wsN : List Nat := [%s]' % wn, 'theorem sub_ok : subOK %s.bx bc cn hn kk = true := by decide +kernel' % parent,
          'theorem trans_ok : transOK (decR %s.rl) (decR rl) cn hn kk = true := transOK_of_K (by decide +kernel)' % parent]
    L += ['theorem %s_%d : %s (cpins bc (decR rl)) p%d = true := by decide +kernel' % (cp, i, cok, i) for i in range(n)]
    L += ['theorem ulb_ok : uLB bc (decR rl) = true := by decide +kernel', 'theorem disj_ok : disjOK (ps.map %s.c) ws = true := by decide +kernel' % cls,
          'theorem caux_ok : caux (ps.map %s.c) ws wsN = true := by decide +kernel' % cls, 'theorem %s : %s bc (decR rl) ps ws wsN = true := by' % (ok, rok),
          '  have hc : ps.all (%s (cpins bc (decR rl))) = true := by' % cok,
          '    simp only [ps, List.all_cons, List.all_nil, %s, Bool.and_true]' % ', '.join('%s_%d' % (cp, i) for i in range(n)),
          '  simp only [%s, hc, ulb_ok, disj_ok, caux_ok, Bool.and_self]' % rok]
    for other, codes in crosses:
        L += cross(unit, name, other, codes)
    return L + ['', 'end %s.%s' % (unit, name), '']


def text(module, line, chart_v, numbers):
    """the whole file; numbers: a function that gives the numbers of a record; chart_v: has the box a record in chart v"""
    unit = '.'.join(module.split('.')[:3])
    word = line.split()[0]
    if word.startswith('cut'):
        _, parts, more, blocks, crosses, digest = line.split()
        L = ['-- parts of %s' % digest] + ['import %s.q%d' % (unit, i) for i in range(int(parts) + int(more))]
        return '\n'.join(L + ['', '/-! %s: %s blocks in %s parts%s -/' % (unit, blocks, parts, (', %s cross theorems in %s more' % (crosses, more) if word[-1] != '1' else '') + ' (%s)' % WAY[word[-1]])]) + '\n'
    after, part = word.startswith('after'), word.startswith(('after', 'split'))
    imports = [q for q in line.split()[1].split(',') if q != '-'] if part else []
    recs = parsed(' '.join(line.split()[2:]) if part else line)
    parent = 'N3BRecs.' + unit.split('.', 1)[1]
    L = ['import U2CL1.U2CK2RecV1', 'import N3BChildKDefsV1', 'import N3BRegionMaskV1', 'import %s' % parent] + ['import U2CL1.U2VFamV1', 'import N3BVSearchV1'] * chart_v
    L += ['import %s.%s' % (unit, q) for q in imports] + ['', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 4000000', '']
    if module == unit:
        L += ['/-! %s (generated by pmReplay2b py/npsown_addon_emit_v1.py; do not edit): the %d u2c / V add-on records that needed own-root cells of box %s hold, as records of v15d '
              '(U2CL1.U2K2.UClsK, U2CL1.U2K3.UClsK3, U2CL1.U2VF.VClsK), with the walks between records of one cell. -/' % (unit, len(recs), unit.split('.')[2]), '']
    else:
        L += ['/-! part of %s (%s): %s -/' % (unit, WAY[word[-1]], 'independent blocks of the generated module, same names' if word[-1] == '1' else
                                              '%s; names and statements of the generated module' % ('cross theorems of its blocks' if after else 'independent blocks without their cross theorems')), '']
    if after:
        for name, _, _, _, crosses in recs:
            L += ['namespace %s.%s' % (unit, name), '', 'open D3PTM.N3B N3B.Child', ''] + [l for other, codes in crosses for l in cross(unit, name, other, codes)] + ['', 'end %s.%s' % (unit, name), '']
        return '\n'.join(L + ['#print axioms ' + f for r in recs for f in facts(unit, r)]) + '\n'
    for r in recs:
        L += record(unit, parent, r, numbers(r))
    ok = [['%s.%s.%s' % (unit, r[0], f) for f in ('sub_ok', 'trans_ok', CHART[r[0].split('__u2')[1][0]][3])] + facts(unit, r) for r in recs]
    return '\n'.join(L + ['#print axioms ' + f for q in ok for f in q] + [''] * (module == unit)) + '\n'
