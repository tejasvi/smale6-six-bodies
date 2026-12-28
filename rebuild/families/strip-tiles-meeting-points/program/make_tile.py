import json, math, os, re, subprocess, sys
sys.dont_write_bytecode = True
if __name__ == '__main__': sys.path.insert(0, os.path.abspath(sys.argv[1]))
import strip_engine as SE
Q30, Q60 = SE.Q30, SE.Q60
B4 = ((0, 0), (0, 1), (1, 0), (1, 1)); _tab = {}

def table(folder, tag):

    f = None
    for l in open(folder + '/index.tsv'):
        if l.startswith(tag + '\t'): f = '%s/%s' % (folder, l.split('\t')[1].strip()); break
    if f is None: raise SystemExit('no tile ' + tag)
    z = subprocess.Popen(['zstd', '-dcq', f], stdout=subprocess.PIPE, text=True); k = '{"t":"%s"' % tag
    for l in z.stdout:
        if l.startswith(k): z.stdout.close(); z.terminate(); z.wait(); return json.loads(l)
    raise SystemExit('no line for tile %s in %s' % (tag, f))

class Tile:
    def __init__(s, R, root):
        s.R, s.root, s.tag = R, root, R['t']; s.ed, s.box, s.T, s.G, s.C0, s.ghead, s.prog = R['g'][:7]; s.G = [tuple(x) for x in s.G]; s.C0 = tuple(s.C0); s.thq, s.tlq, s.kl, s.kh = R['w']
        SE.tile(s.tag, s.G[0], s.G[1], s.C0, s.T, s.kl, s.kh, dict(skip=1.25, mu=.1, win=.7)); s.nums = {}; s.where = {}
        for f, c in R['m'].items():
            for nm, sub, rows, old in c[1]:
                for r in rows:
                    if r[2]: s.nums[r[0]] = tuple(r[2])
                    for u in r[5]:
                        n = {'S': 'E%s', 'F': 'EF%s', 'X': 'EX%s'}.get(u[0], ''); n = n % u[1] if n else 'EH' + '_'.join(map(str, u[1])) if u[0] == 'G' else 'E%d_%d' % (u[1], u[2]); s.where[(r[0], n)] = ('MMA_%s_%s' % (s.tag, nm or f), 'MMA_%s_%s' % (s.tag, f))
        s.nodes, s.key = {}, {}
        if R.get('x'):
            import tree_files; R['e'] = tree_files.bare(R['x'])
        s.walk(R['e'], s.C0, -1, 0); SE.PATH = None; s.path, s.start, s.paths = None, None, {}
        if set(s.nums) - set(s.key):
            at = {}
            for j, (_, C, _) in s.nodes.items(): at.setdefault(tuple(C), j)
            for i, C in s.nums.items():
                if i not in s.key and C in at: s.key[i] = at[C]

    def child(s, C, k, b):
        g1, g2 = s.G; a, d = [1 if x else -1 for x in b]
        if k == 'A': h = C[5] // 2; return (C[0], C[1], C[2], C[3] + (h << 30) * a, C[4] + (h << 30) * d, h)
        h = (C[2] + 1) // 2; o1, o2 = (C[2] - h) * a, (C[2] - h) * d; return (C[0] + o1, C[1] + o2, h, C[3] + g1[0] * o1 + g2[0] * o2, C[4] + g1[1] * o1 + g2[1] * o2, C[5])

    def walk(s, t, C, par, bits):
        while t[0] in 'sw': t = t[-1]
        i = len(s.nodes); s.nodes[i] = (par, C, bits)
        if t[0] in 'LAM' and t[1] is not None: s.key[t[1]] = i
        if t[0] in 'AM':
            for x, b in zip(t[2:], B4): s.walk(x, s.child(C, t[0], b), i, bits + 2)

    def ways(s, together=False):

        if together not in s.paths:
            if s.start is None: import start_states; s.start = start_states.states(s.box[0], s.box[1], *[float(x) for x in s.R['st'].split(',')])
            o = dict(smax=s.R['smax'], bits=28); s.paths[together] = SE.States(s.start, s.box, s.C0, o, s.nodes, s.finished()) if together else SE.Path(s.start, s.box, s.C0, o, s.nodes)
        s.path = s.paths[together]
        class W:
            def at(_, i, lab, cut=None): d = (s.R.get('k') or {}).get(str(i)); return s.path.at(s.key[i], lab, cut if d is None else s.row(i)[d])
        SE.PATH = W()

    def finished(s):

        D = {}
        for c in s.R['m'].values():
            for p in c[1]:
                for r in p[2]:
                    if r[0] in s.key:
                        for u in r[5]: D.setdefault(s.key[r[0]], set()).update([u[1]] if u[0] in 'SFX' else u[1] if u[0] == 'G' else u[1:3])
        return D

    def row(s, i):

        q, L = s.key[i], []
        while q >= 0: L.append(q); q = s.nodes[q][0]
        return L[::-1]

    def file(s, f):

        if f in (s.R.get('y') or {}): return s.R['y'][f]
        head, parts = s.R['m'][f]; name = 'MMA_%s_%s' % (s.tag, f); head = head.replace('@_', 'MMA_%s_' % s.tag); out = []; s.ways(f in (s.R.get('u') or ()))
        for nm, sub, rows, old in parts:
            body, pins = [], {}
            for i, inl, C, kl, kh, us, _ in rows:
                U = []
                for u in us:
                    u = list(u); k = {'S': 3, 'F': 2, 'G': 5, 'Q': 5, 'X': 2}[u[0]]; z = u[k]; u[k] = [complex(z[2 * q], z[2 * q + 1]) for q in range(len(z) // 2)]; U.append(tuple(u))
                b, p = SE.cell_text(i, C or s.nums[i], kl or 1, kh or 0, U, inl); body.append(b); pins['MMA.%s.n%d' % (s.tag, i)] = p
            SE.conv.SKIP = {('MMA.%s.n%d' % (s.tag, r[0]), n) for r in rows for n in (r[6] or ())}; t = SE.final(name if not nm else 'MMA_%s_%s' % (s.tag, nm), sub if nm else head, '\n'.join(body), pins); out.append((nm, t))
        if out[0][0] == '': return out[0][1]
        return head + '\n\n'.join('/-! ### MMA_%s_%s -/\n\n%s' % (s.tag, nm, t.strip('\n')) for nm, t in out) + '\n'

    def first(s):

        zi, nn, C = SE.g['zi'], SE.g['nn'], s.C0
        return '\n'.join([s.ghead.replace('@_', 'MMA_%s_' % s.tag), '/-! Slopes and first square of the disc around the double root, F3 box %+d%+d, T in [%d, %d] / 2^30 (%s %s). -/' % (*s.box, *s.T, s.prog, s.ed), '', 'namespace MMA.%s' % s.tag, '',
                          'def G : MmApl.Slo := ⟨(%s, %s), (%s, %s)⟩' % tuple(zi(v) for x in s.G for v in x), '', 'def C0 : MmApl.ACel := ⟨%s, %s, %s, %s, %s, %s⟩' % (zi(C[0]), zi(C[1]), nn(C[2]), zi(C[3]), zi(C[4]), nn(C[5])), '', 'end MMA.%s' % s.tag, ''])

    def trees(s, out):

        if s.R.get('x'):
            for k, t in s.R['x'].items(): open('%s/MMA_%s_%s.lean' % (out, s.tag, k), 'w').write(t)
            return
        import tree_files; els = {}
        for (i, n), f in s.where.items(): els.setdefault(i, []).append(n)
        for i in els: els[i].sort(key=lambda n: s.order(i, n))
        for i, L in (s.R.get('q') or {}).items(): els[int(i)] = L
        J = dict(tag=s.tag, box=s.box, T=s.T, G=s.G, c0=s.C0, kl=s.kl, kh=s.kh, thq=s.thq, tlq=s.tlq, kind=''); tree_files.write(J, s.R['e'], els, s.where, s.root, out, s.R.get('o'))
        for k, L in (s.R.get('i') or {}).items():
            p = '%s/MMA_%s_%s.lean' % (out, s.tag, k); t = open(p).read().split('\n'); a = [j for j, l in enumerate(t) if re.match(r'import MMA_%s_[bn]\d' % s.tag, l)]
            t[a[0]:a[-1] + 1] = sorted(t[a[0]:a[-1] + 1] + ['import MMA_%s_%s' % (s.tag, f) for f in L]); open(p, 'w').write('\n'.join(t))

    def parts(s):

        K, todo = {'T'}, [s.R['e']]
        if s.R.get('x'): K, todo = set(s.R['x']), []
        while todo:
            t = todo.pop(); todo += [x for x in t if isinstance(x, list)]
            if t[0] == 's': K.add('S%d' % t[1])
        return K | {'G', *s.R['m'], *(s.R.get('y') or {})}

    def order(s, i, n):

        if not hasattr(s, '_o'):
            s._o = {}
            for f, c in s.R['m'].items():
                for nm, sub, rows, old in c[1]:
                    q = nm or f; k = re.match(r'n\d+_(\d+)$', q); k = int(k.group(1)) if k else 10 ** 6 if q.endswith('_x') else 0
                    for r in rows:
                        for j, u in enumerate(r[5]): s._o[(r[0], ('E%s' % u[1]) if u[0] == 'S' else ('E%s%s' % (u[0], u[1])) if u[0] in 'FX' else 'EH' + '_'.join(map(str, u[1])) if u[0] == 'G' else 'E%d_%d' % (u[1], u[2]))] = (k, j)
        return s._o[(i, n)]

def load(root):
    sys.path.insert(0, root + '/engine'); SE.load(root + '/planner.py', '-', '-', root)

def attached():

    P, N = SE.g['P'], sys.modules['ptm_pp_gen_v1']; miss = [n for n, ok in (('tracking', getattr(P.track, '__module__', '') == 'fasttrack_v7'), ('Newton steps', getattr(N.newton, '_fn_orig', None) is not None), ('fits', type(P.taylor3).__name__ == '_Checked')) if not ok]
    if miss and os.environ.get('STRIP_PLAIN') != '1': raise SystemExit('the parts of program/fast are not in place (%s): build them anew with program/fast/build.sh; with STRIP_PLAIN=1 the files are written without them, right but with other last digits' % ', '.join(miss))

def main():
    root, tabs, out = sys.argv[1:4]; os.makedirs(out, exist_ok=True); load(root); attached(); cur = None
    for name in sys.argv[4:]:
        q = name.split('_', 2); tag = q[1] if q[0] == 'MMA' else name; part = q[2] if len(q) > 2 else None
        if cur is None or cur.tag != tag: cur = Tile(table(tabs, tag), root)
        if part and part not in cur.parts(): raise SystemExit('no file %s: the tile %s has no part of this name' % (name, tag))
        P = [part] if part else ['G', 'T'] + sorted({*cur.R['m'], *(cur.R.get('y') or {})})
        for f in P:
            if f[0] in 'ST': cur.trees(out); continue
            t = cur.first() if f == 'G' else cur.file(f); p = '%s/MMA_%s_%s.lean' % (out, tag, f); open(p + '.part', 'w').write(t); os.replace(p + '.part', p)

if __name__ == '__main__':
    main()
