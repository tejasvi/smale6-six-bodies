#!/usr/bin/env python3
"""trees.py writes the Lean files of the 9,285 trees in ../data (72,953 files, all module names that begin with RCN1E).

  python3 trees.py MODULE OUT     writes all files of the tree to which MODULE belongs into the folder OUT
  python3 trees.py --all OUT      writes all files (12.7 GB of text)
  python3 trees.py --list         prints the names of all modules, one a line, and writes nothing

One tree T gives these files:
  RCN1E<T>Base     the 35 constants, the box, and the step from eleven inequalities to "the point lies in the box"
  RCN1E<T>K<j>     the leaves: for each leaf one theorem on its small box, checked by calculation in Lean's kernel
  RCN1E<T>G<g>     only for trees with more than 6,000 leaves: the inner nodes whose leaves all lie in one thousand of leaves
  RCN1E<T>Tree     the other inner nodes, and the theorems tK_root, tK_root_den, tK_coord on the whole box

The data hold one line of JSON for each tree:
  tree         its name T
  form         1, 2 or 3: how the leaves are checked and how the text is laid out (see below)
  program      Lean module with the calculation P (a list of steps on complex numbers)
  conditions   Lean module and name of the conditions that the results of P have to meet ("-": they stand in the first module)
  namespace    Lean namespace of P
  per_file     number of leaves in one file
  class, family, tile     which piece of the proof the box belongs to; they only appear in the head of the file
  fixed        numbers of the inputs that a leaf treats as plain intervals and not as variables
  names        names of the 35 constants
  constants    the constants as [m, n, e], meaning (m + n i) 2^e
  centres, half_widths     the box in eleven real numbers, in units of 2^-64, the centres moved by 2^512 so that they are natural numbers
  cuts         the tree: ["node", k, left, right] halves the box in the direction k; ["leaf", s] is a leaf, s says which alternatives hold

Python 3.8 or later, nothing but its standard library, and the program zstd to open the data.
"""
import glob
import json
import os
import subprocess
import sys
from fractions import Fraction

DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
UNIT = 2 ** 64
SHIFT = 2 ** 512
LEAVES_OF_A_GROUP = 1000
OPTIONS = ['set_option autoImplicit false', 'set_option exponentiation.threshold 2048', 'set_option maxRecDepth 100000',
           'set_option maxHeartbeats 0', 'set_option Elab.async false', 'set_option linter.unusedVariables false', '']
# The constants with a lemma of their own: these are used by name in the files above.
WITH_LEMMA = list(range(0, 10)) + list(range(19, 26)) + list(range(30, 35))

# The heads of the files name the programs that wrote them first. Lean keeps a head /-! .. -/ in the compiled file, so these words stay as
# they were: with other words the compiled file would have another SHA-256 than the one in the published list.
MAKER = 'k05hd2P1'
FIRST_WRITER = {1: 'n1emit/py/kit_emit_n1_tree_v9.py', 2: 'n1emit/py/kit_emit_n1_tree_v10.py', 3: 'n1emit/py/kit_emit_n1_tree_v10.py'}
MASK_NOTE = 'rcoutH13h1 deg0 list'
PACKED_NOTE = 'ctm2dFast1 masked packed, normal / wide fields'

# How a leaf is checked. Form 1: the check and its use are two theorems. Forms 2 and 3: the first of three checks that succeeds.
CHECK_1 = 'K05N1M.V2.leafM1 12 MK P %s KC'
COVER_1 = 'K05N1M.V2.cover_soundM1 12 MK P %s KC'
COVERS_2 = ['CF2D.cover_soundXPBM MK P %s KC', 'CF2DW.cover_soundXPBM MK P %s KC', 'K05N1M.V2.cover_soundM1 12 MK P %s KC']


def numbers(xs):
    return '[' + ', '.join(str(x) for x in xs) + ']'


def real(q):
    """an exact real number as Lean text"""
    q = Fraction(q)
    if q.denominator == 1:
        return '(%d : ℝ)' % q.numerator
    return '((%d : ℝ) / %d)' % (q.numerator, q.denominator)


def halves(centres, widths, k):
    """the two halves of a box in the direction k"""
    m = widths[k] // 2
    left, right, w = list(centres), list(centres), list(widths)
    left[k] -= m
    right[k] += m
    w[k] = m
    return (left, w), (right, list(w))


def walk(cuts, centres, widths):
    """names, leaves and inner nodes of a tree, the leaves from left to right, every inner node behind its two halves"""
    leaves, nodes, count = [], [], [0]

    def go(t, c, w):
        count[0] += 1
        name = 'tK_%d' % count[0]
        if t[0] == 'leaf':
            leaves.append((name, t[1], c, w))
            return name
        (cl, wl), (cr, wr) = halves(c, w, t[1])
        a = go(t[2], cl, wl)
        b = go(t[3], cr, wr)
        nodes.append((name, t[1], c, w, a, b))
        return name

    return go(cuts, centres, widths), leaves, nodes


def base_file(d, leaves, nodes, files_of_leaves):
    t, form, phi, n = d['tree'], d['form'], d['conditions'][1], len(d['centres'])
    mask = [i not in set(d['fixed']) for i in range(n)]
    space = 'RCN1E.' + t
    out = ['import ' + d['program']]
    if d['conditions'][0] != '-':
        out.append('import ' + d['conditions'][0])
    out += ['import RCKitL2.LocCoreV4', 'import TM2BoxX_tm2_v1', 'import K05N1M.KitEV2']
    if form != 1:
        out += ['import CF2D.PMaskV1', 'import CF2DW.PMaskV1']
    out += [''] + OPTIONS
    if form == 1:
        how = 'K05N1M.V2.leafM1 = masked E1 hybrid CXO.E1.leafSelMXHT octG, trie depth 12, mask MK (%d symbols, false = degree 0)' % sum(mask)
    else:
        how = ('first of CF2D.leafKPBM / CF2DW.leafKPBM (%s) / K05N1M.V2.leafM1 (masked E1, trie depth 12), mask MK (%d symbols, '
               'false = degree 0)' % (PACKED_NOTE, sum(mask)))
    out += ['/-! # RCN1E%sBase (%s, generated by %s): constants, box property and InBox bridge of the' % (t, MAKER, FIRST_WRITER[form]),
            'N1 tree %s (class %s, family %s, tile %s, Phi variant %s; %d leaves in %d chunks, %d internal nodes, 0 failed boxes).' % (
                t, d['class'], d['family'], d['tile'], phi, len(leaves), files_of_leaves, len(nodes)),
            'Leaves: %s.' % how, 'Program %s.P. Standard axioms only. -/' % d['namespace'], '',
            'namespace ' + space, 'open C116L.E3 C133R2 TM2L ' + d['namespace'], '', 'noncomputable section', '',
            '/-- the tree constants (program inputs after the box variables) as (mantissa re, mantissa im, exponent) -/',
            'def KC : List (ℤ × ℤ × ℤ) := [%s]' % ', '.join('(%d, %d, %d)' % tuple(k) for k in d['constants']), '',
            'theorem KC_len : KC.length = %d := rfl' % len(d['constants']), '',
            '/-- the leaf input mask (true = symbol, false = degree-0 interval; %s %s) -/' % (MASK_NOTE, d['fixed']),
            'def MK : List Bool := [%s]' % ', '.join('true' if b else 'false' for b in mask), '',
            '/-- the leaf property: the program CNF at the box point with the tree constants appended -/',
            'def QK (xs : List ℝ) : Prop := CNFden (den P (List.map (fun x : ℝ => (x : ℂ)) xs ++ KC.map RCKITL2.dyC)) %s' % phi, '',
            '/-- the root box (biased centres, half widths in units 2^-64) -/',
            'def root_cs : List Nat := %s' % numbers(d['centres']), '', 'def root_hs : List Nat := %s' % numbers(d['half_widths']), '']
    for i, c in enumerate(d['centres']):
        out += ['theorem val_%d : val %d = (%d : ℝ) / 2 ^ 64 := by' % (i, c, c - SHIFT), '  unfold val B; norm_num']
    xs = ['x%d' % i for i in range(n)]
    out += ['', '/-- **the InBox bridge**: coordinatewise exact dyadic bounds give the root box -/', 'theorem inbox_of (%s : ℝ)' % ' '.join(xs)]
    for i in range(n):
        out.append('    (h%d : |x%d - (%d : ℝ) / 2 ^ 64| ≤ (%d : ℝ) / 2 ^ 64)' % (i, i, d['centres'][i] - SHIFT, d['half_widths'][i]))
    out += ['    : InBox root_cs root_hs %s := by' % numbers(xs), '  simp only [InBox, root_cs, root_hs]',
            '  refine ⟨%s, trivial⟩' % ', '.join(['?_'] * n)]
    for i in range(n):
        if form == 3:
            out.append('  · rw [val_%d]; first | exact h%d | exact_mod_cast h%d | simpa using h%d' % (i, i, i, i))
        else:
            out.append('  · rw [val_%d]; exact h%d' % (i, i))
    out += ['', '/-! constant lemmas (the fit constants stay opaque) -/', '']
    checked = ['inbox_of']
    for k in WITH_LEMMA:
        m, im, e = d['constants'][k]
        if im != 0:
            out.append('-- KC[%d] = (%d, %d, %d) is not real: no constant lemma emitted' % (k, m, im, e))
            continue
        out += ['/-- KC[%d] (%s) -/' % (k, d['names'][k]),
                'theorem kc_%d : (KC.map RCKITL2.dyC).getD %d 0 = ((%s : ℝ) : ℂ) := by' % (k, k, real(Fraction(m) * Fraction(2) ** e)),
                '  have e : (KC.map RCKITL2.dyC).getD %d 0 = RCKITL2.dyC (%d, 0, %d) := rfl' % (k, m, e),
                '  rw [e, RCKITL2.dyC_real]; congr 1; norm_num', '']
        checked.append('kc_%d' % k)
    return out + ['end', '', 'end ' + space, ''] + ['#print axioms %s.%s' % (space, x) for x in checked]


def frame(imports, head, d, body):
    """a file of leaves or nodes: imports, options, head, namespace, body"""
    space = 'RCN1E.' + d['tree']
    return (imports + [''] + OPTIONS + [head, '', 'namespace ' + space, 'open C116L.E3 C133R2 TM2L ' + d['namespace'], '',
                                        'noncomputable section', ''] + body + ['end', '', 'end ' + space])


def leaf_file(d, j, leaves):
    t, phi, n = d['tree'], d['conditions'][1], d['per_file']
    body = []
    for name, s, c, w in leaves[j * n:(j + 1) * n]:
        box = '%s %s' % (numbers(c), numbers(w))
        if d['form'] == 1:
            body += ['theorem %s_ok : treeCheckN (%s) (TreeN.leaf %s) %s = true := by decide +kernel' % (name, CHECK_1 % phi, numbers(s), box),
                     'theorem %s : ∀ xs, InBox %s xs → QK xs :=' % (name, box),
                     '  fun xs hb => %s _ _ _ %s_ok xs hb' % (COVER_1 % phi, name), '']
        else:
            body += ['theorem %s : ∀ xs, InBox %s xs → QK xs := by' % (name, box), '  first']
            body += ['  | exact %s (TreeN.leaf %s) _ _ (by decide +kernel)' % (x % phi, numbers(s)) for x in COVERS_2] + ['']
    head = '/-! # RCN1E%sK%d (%s, generated): leaves %d..%d of the N1 tree %s, one decide +kernel per leaf. -/' % (
        t, j, MAKER, j * n, min(len(leaves), (j + 1) * n) - 1, t)
    return frame(['import RCN1E%sBase' % t], head, d, body)


def node_text(nodes):
    out = []
    for name, k, c, w, a, b in nodes:
        box = numbers(c), numbers(w)
        out += ['theorem %s : ∀ xs, InBox %s %s xs → QK xs :=' % ((name,) + box),
                '  cover_split (Q := QK) %d (cs := %s) (hs := %s) (by decide) %s %s' % ((k,) + box + (a, b)), '']
    return out


def group_nodes(d, leaves, nodes):
    """for a tree with more than 6,000 leaves: the nodes by the thousand of leaves in which they lie, and the nodes above"""
    size, n = LEAVES_OF_A_GROUP, d['per_file']
    if size % n:
        size = (size // n + 1) * n
    span = {x[0]: (i, i) for i, x in enumerate(leaves)}
    groups, above = {}, []
    for x in nodes:
        span[x[0]] = (span[x[4]][0], span[x[5]][1])
        g, h = span[x[0]][0] // size, span[x[0]][1] // size
        if g == h:
            groups.setdefault(g, []).append(x)
        else:
            above.append(x)
    return size, groups, above


def closing_file(d, top, leaves, nodes, here, files_of_leaves, groups, size):
    t, phi, n = d['tree'], d['conditions'][1], len(d['centres'])
    if groups:
        imports = ['import RCN1E%sG%d' % (t, g) for g in range(groups)]
        rest = '; %d here, the rest in %d group modules of %d leaves' % (len(here), groups, size)
    else:
        imports, rest = ['import RCN1E%sK%d' % (t, j) for j in range(files_of_leaves)], ''
    head = '/-! # RCN1E%sTree (%s, generated): cover_split assembly of the N1 tree %s (%d internal nodes%s). -/' % (t, MAKER, t, len(nodes), rest)
    xs = ['x%d' % i for i in range(n)]
    body = node_text(here)
    body += ['/-- **the N1 tree %s**: the program CNF holds on the whole root box -/' % t,
             'theorem tK_root : ∀ xs, InBox root_cs root_hs xs → QK xs := fun xs hb => %s xs hb' % top, '',
             '/-- the consumer form (QK unfolded) -/', 'theorem tK_root_den : ∀ xs, InBox root_cs root_hs xs →',
             '    CNFden (den P (List.map (fun x : ℝ => (x : ℂ)) xs ++ KC.map RCKITL2.dyC)) %s := tK_root' % phi, '',
             '/-- the coordinatewise tree hypothesis (root box centres / half widths as reduced rationals) -/',
             'theorem tK_coord (%s : ℝ)' % ' '.join(xs)]
    q = [Fraction(c - SHIFT, UNIT) for c in d['centres']]
    r = [Fraction(w, UNIT) for w in d['half_widths']]
    for i in range(n):
        body.append('    (h%d : |x%d%s| ≤ %s)' % (i, i, ' - ' + real(q[i]) if q[i] else '', real(r[i])))
    body += ['    : CNFden (den P (List.map (fun x : ℝ => (x : ℂ)) %s ++ KC.map RCKITL2.dyC)) %s := by' % (numbers(xs), phi),
             '  apply tK_root_den', '  apply inbox_of']
    for i in range(n):
        body.append('  · have e2 : ((%d : ℝ) / 2 ^ 64) = %s := by norm_num' % (d['half_widths'][i], real(r[i])))
        if q[i] == 0:
            body.append('    have e1 : ((0 : ℝ) / 2 ^ 64) = 0 := by norm_num')
            if d['form'] == 3:
                body.append('    first | (rw [e1, sub_zero, e2]; exact h%d) | (rw [e1, sub_zero]; exact h%d)' % (i, i))
            else:
                body.append('    rw [e1, sub_zero, e2]; exact h%d' % i)
        else:
            body.append('    have e1 : ((%d : ℝ) / 2 ^ 64) = %s := by norm_num' % (d['centres'][i] - SHIFT, real(q[i])))
            if d['form'] == 3:
                body.append('    first | (rw [e1, e2]; exact h%d) | (rw [e1]; simpa using h%d)' % (i, i))
            else:
                body.append('    rw [e1, e2]; exact h%d' % i)
    space = 'RCN1E.' + t
    return frame(imports, head, d, body + ['']) + ['', '#print axioms %s.tK_root_den' % space, '#print axioms %s.tK_coord' % space]


def files(d):
    """all files of one tree: (module name, text)"""
    t = d['tree']
    top, leaves, nodes = walk(d['cuts'], d['centres'], d['half_widths'])
    m = (len(leaves) + d['per_file'] - 1) // d['per_file']
    yield 'RCN1E%sBase' % t, base_file(d, leaves, nodes, m)
    for j in range(m):
        yield 'RCN1E%sK%d' % (t, j), leaf_file(d, j, leaves)
    size, groups, here, g = 0, {}, nodes, 0
    if d['form'] != 1 and len(leaves) > 6000:
        size, groups, here = group_nodes(d, leaves, nodes)
        g = (len(leaves) + size - 1) // size
        per = size // d['per_file']
        for i in range(g):
            of = groups.get(i, [])
            head = '/-! # RCN1E%sG%d (%s, generated): cover_split nodes of the N1 tree %s whose leaves all lie in leaves %d..%d (%d nodes). -/' % (
                t, i, MAKER, t, i * size, min(len(leaves), (i + 1) * size) - 1, len(of))
            yield 'RCN1E%sG%d' % (t, i), frame(['import RCN1E%sK%d' % (t, j) for j in range(i * per, min(m, (i + 1) * per))], head, d, node_text(of)) + ['']
    yield 'RCN1E%sTree' % t, closing_file(d, top, leaves, nodes, here, m, g, size)


def trees(name=None):
    """the lines of the data, all of them or the one of the tree name; a file of the data holds the trees whose names begin with its two letters"""
    want = '{"tree":"%s",' % name
    for p in sorted(glob.glob(os.path.join(DATA, 'trees-%s.jsonl.zst' % (name[:2] if name else '*')))):
        z = subprocess.Popen(['zstd', '-dcq', p], stdout=subprocess.PIPE, encoding='utf-8')
        for line in z.stdout:
            if name is None:
                yield json.loads(line)
            elif line.startswith(want):
                yield json.loads(line)
                break
        z.stdout.close()
        z.wait()


def tree_of(module):
    """the tree to which a module belongs"""
    x = module[5:]
    for end in ('Base', 'Tree'):
        if module.startswith('RCN1E') and x.endswith(end):
            return x[:-4]
    y = x.rstrip('0123456789')
    if not module.startswith('RCN1E') or y == x or y[-1:] not in ('K', 'G'):
        raise SystemExit('not a module of these trees: ' + module)
    return y[:-1]


def main(argv):
    if argv == ['--list']:
        for d in trees():
            for name, _ in files(d):
                print(name)
        return
    if len(argv) != 2:
        raise SystemExit(__doc__)
    what, out = argv
    os.makedirs(out, exist_ok=True)
    written = set()
    for d in trees(None if what == '--all' else tree_of(what)):
        for name, lines in files(d):
            with open(os.path.join(out, name + '.lean'), 'w', encoding='utf-8', newline='\n') as f:
                f.write('\n'.join(lines) + '\n')
            written.add(name)
    if what != '--all' and what not in written:
        raise SystemExit('no such module: ' + what)
    print('%d files written' % len(written))


if __name__ == '__main__':
    main(sys.argv[1:])
