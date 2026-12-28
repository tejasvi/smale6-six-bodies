"""One kill file of the family MF2M: up to eight records of tubes with one tree of label tests each.  row(text) and text(rows) are inverse to each other."""
import re
HEADS = ['mineFar2, 2026-12-25', 'written by y2ToffC1 with kw3.py of mineFar2, 2026-12-25']        # the words in the first comment of a file; Lean stores that comment
SI = re.compile(r'⟨(true|false), (\d+)⟩'); SH = re.compile(r'([+-])(\d+)(m?)')
def short(t):
    """a tree as one word: ⟨false, n⟩ -> +n, ⟨true, n⟩ -> -n, m = times 2^54"""
    f = lambda m: ('-' if m.group(1) == 'true' else '+') + (m.group(2) if int(m.group(2)) % (1 << 54) or m.group(2) == '0' else '%dm' % (int(m.group(2)) >> 54)); return SI.sub(f, t)
def long(t): return SH.sub(lambda m: '⟨%s, %d⟩' % ('true' if m.group(1) == '-' else 'false', int(m.group(2)) << (54 if m.group(3) else 0)), t)
z = lambda l: '[%s]' % ', '.join(l)
OLD = ('MF2M.BoxV1', '(`MF2M.chkH_sound`, `MF2M.tubeKillK_ofH`)', 'EKPS EBLeaf.Fine MF2H MF2M', 'MF2M.Tr', 'MF2M.chkH'); NEW = ('MF2M.BoxV3', '(`MF2M.V3.chk3_sound`, `MF2M.V3.tubeKillK_of3`; with a direction `chk3B_sound`, `tubeKillBdK_of3`)', 'EKPS EBLeaf.Fine MF2H MF2M MF2M.V3', 'MF2M.V3.Tr', 'MF2M.V3.chk3')          # the first packages (MA, MC, ME, MG) stand on the first version of the test
R = re.compile(r'^def r(\d+) : Rc := ⟨\.D1 false, \[([^\]]*)\], \[([^\]]*)\], \[([^\]]*)\], \[([^\]]*)\], (\d+), \[(.*)\]⟩$'); T = re.compile(r'^def t(\d+) : MF2M\.(?:V3\.)?Tr := (.*)$'); D = re.compile(r'^def d(\d+) : P55S\.Bd := ⟨(.*)⟩$'); H = re.compile(r'^/-! MF2M\.(\w+)\.(\w+) \((.*); input 3, curve I\): ')
def rows(t):
    """(package, file, head, [dict(n, pc, h, rad, rad2, wd, cen, tree, dir)])"""
    pk = fn = hd = None; o = []
    for l in t.split('\n'):
        if l.startswith('def r'): m = R.match(l); o.append(dict(n=int(m.group(1)), pc=m.group(2), h=m.group(3), rad=m.group(4), rad2=m.group(5), wd=int(m.group(6)), cen=m.group(7), dir=None))
        elif l.startswith('def t'): m = T.match(l); assert int(m.group(1)) == o[-1]['n']; o[-1]['tree'] = short(m.group(2))
        elif l.startswith('def d'): m = D.match(l); assert int(m.group(1)) == o[-1]['n']; o[-1]['dir'] = m.group(2)
        elif l.startswith('/-! '): m = H.match(l); pk, fn, hd = m.groups()
    return pk, fn, hd, o
def text(pk, fn, hd, o):
    lib, by, op, tr, ck = OLD if pk in ('MA', 'MC', 'ME', 'MG') else NEW; s = ['import %s\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n/-! MF2M.%s.%s (%s; input 3, curve I): both lifts of these tubes of kind D1 minus are dead %s -/\n\nnamespace MF2M.%s.%s\n\nopen %s\n' % (lib, pk, fn, hd, by, pk, fn, op)]
    for d in o:
        n = d['n']; s.append('def r%d : Rc := ⟨.D1 false, [%s], [%s], [%s], [%s], %d, [%s]⟩' % (n, d['pc'], d['h'], d['rad'], d['rad2'], d['wd'], d['cen'])); s.append('def t%d : %s := %s' % (n, tr, long(d['tree'])))
        s.append('def d%d : P55S.Bd := ⟨%s⟩\ntheorem r%d_ok : %sB d%d r%d t%d = true := by decide +kernel\n' % (n, d['dir'], n, ck, n, n, n) if d['dir'] else 'theorem r%d_ok : %s r%d t%d = true := by decide +kernel\n' % (n, ck, n, n))
    s.append('end MF2M.%s.%s\n' % (pk, fn)); return '\n'.join(s) + '\n' + '\n'.join('#print axioms MF2M.%s.%s.r%d_ok' % (pk, fn, d['n']) for d in o) + '\n'
