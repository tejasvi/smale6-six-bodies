"""links.py: the texts that join a tube of another folder with the tests of this one (called by tubes.py).

One item of the table is one tube:
    p    its name here      c    the record of the tube (module and prefix)      k    kind and sign
and either
    n    the record with the tests of the whole tube, f the rule that joins them (s: another statement than TubeKill)
or the tube is closed by smaller tubes inside:
    K    the module that holds the big record and the cover, or, if the big record is written here, pc, h, u as in tubes.py and v, the cover
    t    the theorem that the tube is a true enclosure
    q    the smaller tubes: rule, theorem of the tube, record with its tests
    w, b (some tubes) sixteen wider radii and the box that belongs to them; Lean checks the tube once more with these
A tube with the letter g is closed as a whole by the rule f, in the weaker form TubeKillZ; e = 1: its numbers are compared before.
In a rule stand {p} for the name here, {n} for the record, {z} for the same name in the tree file of that record, {t} for the theorem of the tube, {i} for the proof that the smaller tube lies inside, and Y for (by decide +kernel)."""
import re

HEAD = 'theorem %s_%s : %s K9 K6 %s prog%s out%s %s_pc %s_h %s_rR %s_rI %s_nw.1 :='
YES = '(by decide +kernel)'


def _module(name):
    return name.rsplit('.', 1)[0] if '.' in name else None


def _tree(n):
    a = n.rsplit('.', 1)
    return a[0] + 'Z.' + a[1]


def _rule(f, n, t='', i='', p=''):
    if '{z}' in f:
        f = f.replace('{z}', _tree(n))
    return re.sub(r'\bY\b', YES, f).replace('{n}', n).replace('{t}', t).replace('{i}', i).replace('{p}', p)


def item_lines(I, W):
    p, c, k = I['p'], I['c'], I['k']
    s, L = W.LAST[k], W.LEAN[k]
    if 'g' in I:
        n = I['n']
        e = ['theorem %s_rec : recOK K9 K6 ts6 %s_nw.1 %s_T = true := by decide +kernel' % (p, c, n)] if I.get('e') else []
        return e + [HEAD % (p, 'killZ', 'TubeKillZ', L, s, s, c, c, c, c, c), '  killZ_of_kill (%s)' % _rule(I['f'], n, p=p), '']
    if 'n' in I:
        return [HEAD % (p, 'kill', I.get('s', 'TubeKill'), L, s, s, c, c, c, c, c) + ' ' + _rule(I['f'], I['n'])]
    out, own = [], 'K' not in I
    P = p if own else '%s.%s' % (I['K'], p)
    if own:
        x0, y0, (w, D) = W.numbers(I)
        rR, rI = (c + '_rR', c + '_rI') if 'w' not in I else (p + '_wR', p + '_wI')
        if 'w' in I:
            v = (rR, rI)
            out += ['noncomputable def %s : List ℕ := %s' % (rR, W.zl(I['w'][:8])), 'noncomputable def %s : List ℕ := %s' % (rI, W.zl(I['w'][8:])), 'noncomputable def %s_wB : List (ℤ × ℤ × ℕ × ℕ) := %s' % (p, I['b'])]
            out += ['theorem %s_wok : (MixTMS.checkE K9 K6 K6 K3 K9_lok K6_lok 3 8 prog%s out%s %s_pc %s_h %s %s %s_nw.1 %s_nw.2 && rcB K9 K6 %s_nw.1 %s %s %s_wB) = true := by decide +kernel' % ((p, s, s, c, c) + v + (c, c, c) + v + (p,))]
            out += ['theorem %s_wC : TubeC K9 K6 prog%s out%s %s_pc %s_h %s %s %s_nw.1 %s_wB :=' % ((p, s, s, c, c) + v + (c, p)), '  tubeC_of K9 K6 K6 K3 K9_lok K6_lok rfl rfl rfl prog%s out%s prog%s_ok _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) %s %s rfl rfl _ _ %s_wB %s_wok' % ((s, s, s) + v + (p, p))]
        out += ['noncomputable def %s_T : RecD := ⟨%s_pc, %s_h, %s, %s, %d, %s⟩' % (p, c, c, rR, rI, w, W.pl(D)), 'theorem %s_rec : recOK K9 K6 ts6 %s_nw.1 %s_T = true := by decide +kernel' % (p, c, p)]
        out += ['theorem %sq%d_inc : partB K6 ts6 pr6 TB.xyz %s_T %s_T = true := by decide +kernel' % (p, j, p, q[2]) for j, q in enumerate(I['q'])]
        out += ['noncomputable def %s_Ss : List RecD := [%s]' % (p, ', '.join(q[2] + '_T' for q in I['q'])), 'noncomputable def %s_cv : Cv := %s' % (p, I['v']), 'theorem %s_cov : cvB %s_Ss %s_cv (ibOf %s_T) = true := by decide +kernel' % (p, p, p, p)]
    h = ''.join('part_cons (%s) (' % _rule(q[0], q[2] or '%sq%d' % (P, j), q[1], '%sq%d_inc' % (P, j)) for j, q in enumerate(I['q']))
    return out + [HEAD % (p, 'killZ', 'TubeKillZ', L, s, s, c, c, c, c, c), '  %s (LS := TB.xyz) (T := %s_T) (Ss := %s_Ss) TB.xyz_ok rfl %s_rec %s rfl rfl (%spart_nil%s) %s_cov%s' % ('P55XTM.fatW_of' if 'w' in I else 'fat_of', P, P, P, p + '_wC' if 'w' in I else I['t'] or c + '_tubeC', h, ')' * len(I['q']), P, ' ' + YES if 'w' in I else ''), '']


def modules(items):
    """what the items need: the modules of the tubes, the modules of the tests"""
    A, B = set(), set()
    for I in items:
        A.add(_module(I['c']))
        if 'n' in I:
            B.add(_module(_tree(I['n']) if '{z}' in I['f'] else I['n']))
            continue
        if I['t']:
            A.add(_module(I['t']))
        if 'K' in I:
            B.add(I['K'])
        for q in I['q']:
            A.add(_module(q[1]))
            B.add(_module(q[2]))
    return A - {None}, B - {None}


def fill(frame, me, extra, items, W):
    """extra: modules that hold the theorems of the big tubes"""
    out, (A, B) = [], modules(items)
    for l in frame:
        if l == '@N1':
            out += ['import %s' % m for m in sorted(A | B | set(extra))]
        elif l == '@N2':
            out += ['import %s' % m for m in sorted(A)] + ['import %s' % m for m in sorted(B)]
        elif l == '@T':
            for I in items:
                out += item_lines(I, W)
        elif l == '@P':
            out += ['#print axioms %s.%s_%s' % (me, I['p'], 'kill' if 'n' in I and 'g' not in I else 'killZ') for I in items if not re.fullmatch(r'r\d+a\d+', I['p'])]
        else:
            out.append(l.replace('@me@', me))
    return '\n'.join(out)
