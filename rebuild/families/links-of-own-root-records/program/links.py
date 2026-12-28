"""The lines of a file N3BOwnL from its line in data/<slab and root>.tsv.xz.

A line holds, for each own-root record of the file in its order,  record<parent:way:codes:codes:codes:others
  record   k3_3_3_2__o6w = part (3, 3, 2) of the box cut three times in half in each direction, and the letters of its run (o6, o10: the degree)
  parent   the record it lies in, or nothing for the box itself;  way   d or u, two ways to write the proof that its root tube lies in the one of the parent
  codes    small whole numbers, one for each two tubes: within the record, against the record of the whole box, against the part of that record that is kept;
           - = no such list. A code is written as one letter 0..9 a..z (a = 10), n equal ones after another as 0(n)
  others   other records of the same cell with the codes against them
Before that may stand: keep=<solutions left out>;<codes> the part of the record of the whole box that is kept (1 yes, 0 no), and part=<files it imports> for a
part of a file that was too long; 'cut parts blocks SHA-256' stands for the file that joins the parts. The first word says which modules are imported: 1 = the
definitions for degree 10, 2 = the records N3BOwnMB of the box, 3 = both, 0 = none of them."""
import re

LETTERS = '0123456789abcdefghijklmnopqrstuvwxyz'


def codes(s):
    """the list of a code string, as text"""
    return ', '.join(', '.join([str(LETTERS.index(c))] * int(n or 1)) for c, n in re.findall(r'(\w)(?:\((\d+)\))?', s))


def short(v):
    """the code string of a list"""
    out, i = '', 0
    while i < len(v):
        j = i
        while j < len(v) and v[j] == v[i]:
            j += 1
        c = LETTERS[v[i]]
        out += c * (j - i) if j - i < 4 else '%s(%d)' % (c, j - i)
        i = j
    return out


def ten(name):
    return '__o10' in name


def cell(name):
    k, *idx = map(int, name.split('__')[0][1:].split('_'))
    return k, idx


def block(whole, rec, parent, way, wn, xrec, xkeep, others):
    """the lines of one record, and the names of its theorems"""
    own, box, unit = 'N3BOwnR.%s.%s' % (whole, rec), 'N3BRecs.' + whole, 'N3BOwnL.' + whole
    (k, idx), (kp, ip) = cell(rec), cell(parent) if parent else (0, [0, 0, 0])
    n = 2 ** (k - kp)
    up, root = 'N3BOwnR.%s.%s' % (whole, parent) if parent else box, '.rl6' if parent and ten(parent) else '.rl'
    x, mine = '10' if ten(rec) else '', '.rl6' if ten(rec) else '.rl'
    L = ['namespace %s.%s' % (unit, rec), '', 'open D3PTM.N3B N3B.Child', '',
         'noncomputable def cn : List Int := [%s]' % ', '.join(str(2 * (i - j * n) + 1 - n) for i, j in zip(idx, ip)), 'noncomputable def hn : List Int := [1, 1, 1]',
         'noncomputable def kk : Nat := %d' % (k - kp), 'noncomputable def wsN : List Nat := [%s]' % codes(wn),
         'theorem sub_ok : subOK %s.bx %s.bx cn hn kk = true := by decide +kernel' % (up, own),
         'theorem in_ok : U2CL1.Own.ownInOK (decR %s%s) (decR %s%s) cn hn kk = true := by%s' % (up, root, own, mine, ' decide +kernel' if way == 'd' else '')]
    if way == 'u':
        L += ['  unfold U2CL1.Own.ownInOK U2CL1.Own.ownInJ', '  dsimp only', '  rw [← SPSP1.D3PTM.substAffK_eq, ← SPSP1.D3PTM.substAffK_eq]', '  decide +kernel']
    L += ['theorem self_sub : subOK %s.bx %s.bx [0, 0, 0] [1, 1, 1] 0 = true := by decide +kernel' % (own, own),
          'theorem self_ok : transOK%s (decR %s%s) (decR%s %s.rl) [0, 0, 0] [1, 1, 1] 0 = true := transOK%s_of_K (by decide +kernel)' % (x, own, mine, x, own, x),
          'theorem caux_ok : caux%s %s.cs %s.ws wsN = true := by decide +kernel' % (x, own, own),
          'theorem hL : NPSOWN.OwnLink %s.root_ok %s.hrC := %s sub_ok in_ok'
          % (box, own, 'NPSOWN.OwnLink.trans %s.%s.hL %s.hrC' % (unit, parent, own) if parent else 'NPSOWN.OwnLink.direct %s.hrC' % own)]
    names = ['sub_ok', 'in_ok', 'self_sub', 'self_ok', 'caux_ok', 'hL']
    if xrec != '-':
        L += ['noncomputable def xrec : List Nat := [%s]' % codes(xrec), 'theorem cross_rec : crossOK %s.cs %s.cs xrec = true := by decide +kernel' % (own, box)]
        names.append('cross_rec')
    if xkeep != '-':
        L += ['noncomputable def xreck : List Nat := [%s]' % codes(xkeep),
              'theorem cross_rec_k : crossOK %s.cs (N3B.Child.maskL %s.keepP %s.cs) xreck = true := by decide +kernel' % (own, unit, box)]
        names.append('cross_rec_k')
    for other, s in others:
        L += ['noncomputable def x_%s : List Nat := [%s]' % (other, codes(s)),
              'theorem cross_%s : crossOK %s.cs N3BOwn%s.%s.%s.cs x_%s = true := by decide +kernel' % (other, own, 'R' if '__o' in other else 'MB', whole, other, other)]
        names.append('cross_' + other)
    return L + ['', 'end %s.%s' % (unit, rec), ''], ['%s.%s.%s' % (unit, rec, t) for t in names]


def kept(unit, out, keep):
    """which solutions of the record of the whole box are kept"""
    return ['namespace %s' % unit, '', '/-- the band classes kept in the parent block (band_no_kill %s excluded: re-tubed by own-root records) -/' % out,
            'def keepP : List Bool := [%s]' % codes(keep).replace('1', 'true').replace('0', 'false'), '', 'end %s' % unit, '']


def text(module, line):
    """the whole file"""
    whole = '.'.join(module.split('.')[1:3])
    unit = 'N3BOwnL.' + whole
    words = line.split(' ')
    if words[0] == 'cut':
        L = ['-- parts of %s' % words[3]] + ['import %s.q%d' % (unit, i) for i in range(int(words[1]))]
        return '\n'.join(L + ['', '/-! %s: %s blocks in %s parts (npsHoles1 split_ns_v1.py) -/' % (unit, words[2], words[1])]) + '\n'
    more = int(words.pop(0))
    L = ['import N3BChildKDefsV1'] + ['import N3BChild10DefsV1'] * (more & 1) + ['import NPSOWN.GuardV1', 'import N3BRecs.%s' % whole, 'import N3BOwnR.%s' % whole] + ['import N3BOwnMB.%s' % whole] * (more >> 1)
    if words[0].startswith('part='):
        L += ['import %s.%s' % (unit, q) for q in words.pop(0)[5:].split(',') if q]
    L += ['', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 4000000', '']
    L += ['/-! part of %s (npsHoles1 split_ns_v1.py): independent blocks of the generated module, same names -/' % unit if module != unit else
          '/-! %s (generated by pmReplay2b py/npsown_emit_v1.py; do not edit): link and cross checks of the own-root add-on records of NP-S box %s: inclusion in the root parent '
          '(subOK, ownInOK), identity transport, OwnLink to the band root, crosses. -/' % (unit, whole.split('.')[1]), '']
    if words and words[0].startswith('keep='):
        out, keep = words.pop(0)[5:].split(';')
        L += kept(unit, out, keep)
    facts = []
    for w in words:
        head, way, wn, xrec, xkeep, others = w.split(':')
        rec, parent = head.split('<')
        lines, names = block(whole, rec, parent, way, wn, xrec, xkeep, [o.split('=') for o in others.split(';') if o])
        L += lines
        facts += names
    return '\n'.join(L + ['#print axioms ' + f for f in facts] + [''] * (module == unit)) + '\n'
