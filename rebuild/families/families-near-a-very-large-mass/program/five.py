"""Kind C: one group of five solution families that lie close together near r = 0 (given by an equation of degree five), one group a file.
Their trees of boxes were found by a search that is not part of this folder; data/five.tsv.xz keeps them."""
import re
import certificates
import forms
import series as S

num = lambda x: '(%d)' % x if x < 0 else '%d' % x


def read(text, mod, name='c0'):
    """a group in the Lean text W0AB/T0K5/<file>.lean: the same fields as in certificates.read, 26 polynomials"""
    f = {k: certificates.ints(re.search(r'^def %s_%s : .*?:= (.*)$' % (name, k), text, re.M)[1]) for k in ('pc', 'h', 'rR', 'rI')}
    z = certificates.ints(re.search(r'^def %s_Xn : .*?:= (\[.*?\])\s*$' % name, text, re.M | re.S)[1])
    W, d, w2, w3, b, sh = map(int, re.search(r'^noncomputable def %s_X : .*pos (\d+) (\d+) (\d+) (\d+)\) (\d+) (\d+)\)' % name, text, re.M).groups())
    gR, gM, cd = map(int, re.search(r'^theorem %s_ok : checkCl K(\d+) K(\d+) K(\d+) ' % name, text, re.M).groups())
    n = len(S.monos(cd))
    assert W in (160, 192, 224) and d == cd and sh == 20 and len(z) == 52, mod
    return dict(mod=mod, name=name, W=W, cfg=(gR, gM, cd), pc=f['pc'], h=f['h'], rR=f['rR'], rI=f['rI'], X=[(certificates.unpack(a, b, n), certificates.unpack(c, b, n)) for a, c in zip(z[::2], z[1::2])], A2=None)


def text(module, c, cls, cuts, leaves, polys_line, split=()):
    """cls: true or false, the class of the row; cuts: the tree, 1 2 3 = the box is halved in this direction (first the lower half, then the upper one), . = a small box;
    leaves: the two numbers of every small box, which say to Lean how the test is to be done there.  Lean checks every small box.
    split: if the group is spread over several files, CP..D with the definitions, CP..P1, P2 .. with some small boxes each, and the file that joins them: how many boxes in each"""
    base, part = module, ''
    if module.split('.')[1] == 'CP':
        m = re.fullmatch(r'PMH1T0K\.CP\.(R\d+\.M\d+)(D|P\d+)', module)
        base, part = 'PMH1T0K.C.' + m[1], m[2]
    P = certificates.polynomials(c)
    U = [tuple(map(int, x.split(':'))) for x in leaves.split(',')]
    row = module.split('.')[2][1:]
    q = '%s.%s_' % (c['mod'], c['name'])
    pc, h, rR, rI, X = (q + x for x in ('pc', 'h', 'rR', 'rI', 'X'))
    gR, gM, cd = c['cfg']
    cut = []

    def top(B):
        nonlocal at
        w = cuts[at]
        at += 1
        if w == '.':
            cut.append((U[len(cut)], B))
            return '(.cut %d)' % (len(cut) - 1)
        x, y = forms.halves(B, int(w) - 1)
        a = top(x)
        return '(.n%s %s %s)' % (w, a, top(y))
    at = 0
    pt = top(forms.FULL)
    assert at == len(cuts) and len(cut) == len(U), ('the tree does not fit', module)
    k = len(cut)
    assert not split or sum(split) == k, module
    leaf = 'leafCG %s %s %s p0' % (cls, pc, h)
    if c['W'] == 160:
        first, space = polys_line(0, P), 'MixTMKits5'
    else:                # wider numbers: the coefficients one by one
        first, space = 'noncomputable def p0 : List CP := [%s]' % ', '.join('⟨[%s], [%s], %d, %d⟩' % (', '.join(map(num, a)), ', '.join(map(num, b)), r, e) for a, b, r, e in P), 'MixTMKitsW%d' % c['W']
    D = [['noncomputable def s%d : HDP1.KL2.KT := (.leaf %d %d 0)' % (i, u[0], u[1]), 'noncomputable def b%d : Bx := ⟨%s⟩' % (i, ', '.join(num(x) for x in B))] for i, (u, B) in enumerate(cut)]
    T = ['theorem h%d : treeR (%s) (fun _ => false) s%d b%d = true := by decide +kernel' % (i, leaf, i, i) for i in range(k)]
    J = ['noncomputable def sf : ℕ → HDP1.KL2.KT'] + ['  | %d => s%d' % (i, i) for i in range(k)] + ['  | _ => .drop', 'noncomputable def cf : ℕ → Bx'] + ['  | %d => b%d' % (i, i) for i in range(k)] + ['  | _ => Bx.top', 'noncomputable def pt : PT := %s' % pt]
    J += ['theorem hp : polysG K%d (envMof K%d K%d 26 %s %s %s %s (xR K%d K%d %s)) 26 p0 = true := by decide +kernel' % (gM, gR, gM, pc, h, rR, rI, gR, cd, X)]
    J += ['theorem hh : ∀ j < %d, treeR (%s) (fun _ => false) (sf j) (cf j) = true' % (k, leaf)] + ['  | %d, _ => h%d' % (i, i) for i in range(k)] + ['  | m + %d, h => absurd h (by omega)' % k]
    J += ['theorem k0 : killC %s K%d K%d K%d %s %s %s %s %s p0 (plug sf pt) = true := killC_split %d cf sf pt hp hh (by decide +kernel)' % (cls, gR, gM, cd, pc, h, rR, rI, X, k)]
    imports, shown = ['FPK.PackV1', 'PMH1T0K.KJC', c['mod']], ['k0']
    piece = base.replace('.C.', '.CP.')
    if not split:
        body = [first] + [l for d, t in zip(D, T) for l in d + [t]] + J
    elif part == 'D':
        body, shown = [first] + [l for d in D for l in d], []
    elif part:
        j = int(part[1:])
        a, e = sum(split[:j - 1]), sum(split[:j])
        body, imports, shown = T[a:e], [piece + 'D'], ['h%d' % i for i in range(a, e)]
    else:
        body, imports = J, imports + ['%sP%d' % (piece, j + 1) for j in range(len(split))]
    H = ['import ' + x for x in imports] + ['', 'set_option autoImplicit false', 'set_option linter.all false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '',
         '/-! kill of one five-lift cluster of the fold row %s, which begins at t = 0 (pmHoles1 t0clu_v1.py, 2026-12-24; INPUT 3, hD): data of the certificate from the module of the row, one theorem a box of (r, t, v) -/' % row, '', 'namespace ' + base, '', 'open MixTM5 MixTMS %s HDP1.KL2 FPK PMH1T0K' % space, '']
    return '\n'.join(H + body + ['', 'end ' + base] + [''] * bool(shown) + ['#print axioms %s.%s' % (base, x) for x in shown]) + '\n'
