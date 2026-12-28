"""write.py MODULE OUT | @LIST OUT | --all OUT [K N] | --sums [K N] | --names : writes the Lean texts of the packages SQ0HG.. and SQ2HG.. to OUT/<module>.lean
(--sums: writes nothing, prints module TAB SHA-256; K N: only every N-th module, from the K-th on, to run many side by side).

A module joins certificates.  A certificate module <pre>K_<unit>_m000, m001, .. holds a box, cut by a tree into numbered pieces, and tests on these pieces in ranges of c.  The module here proves for each of them that
the whole box is excluded (root_..), and then for the box of the unit, which a second tree cuts into the boxes of its certificates (uroot_..).  The proofs run through the numbers by halving.

data/units.tsv.zst, one line a unit, in the order of the modules: module (empty = the one before); style (data/styles.json); name of the unit; its box, ten whole numbers; the packed tree in hexadecimal;
number of pieces of every certificate (n = tests in ranges of 16, n/c = of c; k:n = the certificate is not _m<its place> but _m<k>).  A unit without certificates holds its tree in the module itself; then the last field is a point, and an h before the
tree says that it is packed in the second way (unpackT2)."""
import hashlib, json, os, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data'); CERT = 'Smale6AllMasses.CaseIpB2.NSO2.Cert.'


def number(v): return '(%d)' % v if v < 0 else '%d' % v


def halved(a, n, p, leaf, o):
    """the proof for the numbers a .. a + n - 1, appended to the list o"""
    if n == 1: o.append('(PackW.allR_one %s %d %s)' % (p, a, leaf(a))); return
    m = n // 2; o.append('(PackW.allR_split %s %d %d %d %d %d rfl rfl\n    ' % (p, a, m, n - m, a + m, n)); halved(a, m, p, leaf, o); o.append('\n    '); halved(a + m, n - m, p, leaf, o); o.append(')')


def text(module, style, units):
    """units: list of (name, box, tree, certificates); certificates: list of (pieces, range, number) or None"""
    kill, check, ns, all_ = (style[k] for k in ('kill', 'check', 'namespace', 'all')); pre = module[:style['prefix']] + 'K_'; names = [[pre + '%s_m%03d' % (u, x[2]) for x in c or ()] for u, _, _, c in units]
    L = [style['head'].replace('@MODULE@', module).replace('@UNITS@', str(len(units)))] + ['import ' + m for x in names for m in x] + ['', style['options'], 'namespace ' + CERT + module, '', style['open'], '']; o = []
    for (u, box, tree, certs), mods in zip(units, names):
        L.append('noncomputable def U_%s : Box := (Box.mk %s)' % (u, ' '.join(map(number, box))))
        if certs is None:
            L += ['kcheck ui_%s : PackW.okB (%s.%s 0 U_%s 255 (%s (nat_lit 0x%s)))' % ((u, check, 'treeCheckH', u, 'unpackT2', tree[1:]) if tree[0] == 'h' else (u, check, 'treeCheck', u, 'unpackT', tree)), 'theorem uroot_%s : %s U_%s := %s.%s 0 _ _ (PackW.eq_of_okB _ ui_%s)' % (u, kill, u, ns, all_, u), '']; continue
        for m, (n, c, _) in zip(mods, certs):
            M = CERT + m; p, l = 'Pm_' + m, 'leaf_' + m
            L += ['def %s (j : Nat) : Prop := %s (%s.EL.getD j (%s.R, 0)).1' % (p, kill, M, M), 'theorem %s (j : Nat) (h : %s.okAt j = true) : %s j := %s.%s 0 _ _ (PackW.eq_of_okB _ h)' % (l, M, p, ns, all_), 'theorem root_%s : %s %s.R :=' % (m, kill, M),
                  '  %s.treeChunk 0 %s.R 255 (by decide) %s.T0 %s.EL kdecide%%' % (ns, M, M, M), '    (PackW.mem_of_allR %s.EL (%s.R, 0) (fun x => %s x.1) %d kdecide%%' % (M, M, kill, n)]
            o = []; halved(0, n, p, lambda k: '(%s %d (Smale6AllMasses.CaseIpB2.NSVPackK.okRange_get %s.okAt %d %d %s.ch%d %d (by decide)))' % (l, k, M, k // c * c, min(c, n - k // c * c), M, k // c, k % c), o); L.append('    ' + ''.join(o) + ')')
        n = len(mods)
        L += ['noncomputable def T_%s : NSTree := unpackT (nat_lit 0x%s)' % (u, tree), 'noncomputable def EL_%s : List (Prod Box Nat) := (%s.treeCheck 0 U_%s 255 T_%s).2' % (u, check, u, u), 'def PU_%s (k : Nat) : Prop := %s (EL_%s.getD k (U_%s, 0)).1' % (u, kill, u, u),
              'theorem uroot_%s : %s U_%s :=' % (u, kill, u), '  %s.treeChunk 0 U_%s 255 (by decide) T_%s EL_%s kdecide%%' % (ns, u, u, u), '    (PackW.mem_of_allR EL_%s (U_%s, 0) (fun x => %s x.1) %d kdecide%%' % (u, u, kill, n)]
        o = []; halved(0, n, 'PU_' + u, lambda k: '(PackW.subst_box (fun B => %s B) _ _ (kdecide%% : (EL_%s.getD %d (U_%s, 0)).1 = %s.R) root_%s)' % (kill, u, k, u, CERT + mods[k], mods[k]), o); L += ['    ' + ''.join(o) + ')', '']
    return '\n'.join(L + ['end ' + CERT + module, ''] + ['#print axioms %s%s.uroot_%s' % (CERT, module, u[0]) for u in units[:3]]) + '\n'


def certificate(i, w):
    if ':' in w: i, w = w.split(':')
    n, c = w.split('/') if '/' in w else (w, 16); return int(n), int(c), int(i)


def modules():
    """module -> (style, units), in the order of the table"""
    styles = json.load(open(os.path.join(DATA, 'styles.json'))); T = {}; t = subprocess.run(['zstd', '-dcq', '--long=27', os.path.join(DATA, 'units.tsv.zst')], stdout=subprocess.PIPE, check=True).stdout.decode(); m = None
    for l in t.splitlines():
        f = l.split('\t')
        if f[0]: m = f[0]; T[m] = (styles[int(f[1])], [])
        c = None if f[5] == '.' else [certificate(i, x) for i, x in enumerate(f[5].split(' '))]; T[m][1].append((f[2], [int(x) for x in f[3].split(' ')], f[4], c))
    return T


def main(a):
    T = modules()
    if a == ['--names']: print(*T, sep='\n'); return
    if a[:1] in (['--all'], ['--sums']): share = [int(x) for x in a[2 if a[0] == '--all' else 1:]] or [0, 1]; W = list(T)[share[0]::share[1]] if 0 <= share[0] < share[1] else sys.exit('the shares of N are numbered from 0 to N-1')
    elif len(a) == 2: W = [l.strip() for l in open(a[0][1:]) if l.strip()] if a[0][0] == '@' else [a[0]]
    else: sys.exit(__doc__)
    for m in W:
        if m not in T: sys.exit('not a module of this folder: ' + m)
        t = text(m, *T[m]).encode()
        if a[0] == '--sums': print(m, hashlib.sha256(t).hexdigest(), sep='\t', flush=True); continue
        os.makedirs(a[1], exist_ok=True); f = os.path.join(a[1], m + '.lean'); p = '%s.%d' % (f, os.getpid())
        with open(p, 'wb') as o: o.write(t)
        os.replace(p, f)


if __name__ == '__main__': main(sys.argv[1:])
