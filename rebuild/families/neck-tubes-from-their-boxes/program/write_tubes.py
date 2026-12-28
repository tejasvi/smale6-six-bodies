#!/usr/bin/env python3
"""write_tubes.py OUT MODULE | OUT @LIST [PROCESSES]: writes tubes of the neck as Lean texts, each out of its line in data/files.tsv alone.  With - for OUT nothing is written, only module and SHA-256 of every text are printed.

A line of the table: module, kind (strip, near, large, cell), box, part of the box, names of the solutions, chart of each solution (kind cell only),
form of the last digits.  The form is not used here: make.sh and make_all.sh set the surroundings for it before Python starts.
For every module two texts are written: the tubes with their certificates, and with the ending Facts the statement about them.

  strip   septic solutions beside e = 0: start by formula at e = 0, Newton in sixteen steps to the centre of the block, then from cut to cut down to the part
  near    the four near solutions of the lower neck: start by the limit e -> 0, followed to the centre of the box
  large   the eight large solutions: start from the nearest cell of data/starts_large_solutions.json, followed to the centre, then from half to half
  cell    all other solutions over a whole cell: carried from the named solutions at one mass along a straight way
Then for each solution: certificate (centre polynomial, approximate inverse, radii) and exclusion test, both checked here in the same whole numbers as in Lean."""
import collections, json, multiprocessing as mp, os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0)
import numpy as np
TABLE = os.path.join(HERE, '..', 'data', 'files.tsv'); SETTINGS = [(6, 3, 8, 6), (8, 5, 10, 6)]; _M = {}


def modules(kind):
    """charts of a kind, made once in each process"""
    if kind in _M: return _M[kind]
    if kind == 'strip':
        import pkchart_v3 as C, charts_nt_v3 as CN, leaf_gen_v2 as LG, pk2_seeds_nt_v1 as SD
        a = CN.nt().kernels(); h = CN.nth(); h.KU, h.KJ = a.KU, a.KJ; m = dict(C=C, LG=LG, SD=SD, ch=(a, h))
    elif kind in ('near', 'large'):
        import charts_h_v1 as H, charts_i_v1 as I, h_start_v1 as HS, i_start_v1 as IS, leaf_gen_v4 as LG
        m = dict(H=H, I=I, HS=HS, IS=IS, LG=LG, K={})
    else:
        import nt_lib_v10 as L, charts_w_v1 as CW, leaf_gen_v4 as LG
        L.setup(); m = dict(L=L, CW=CW, LG=LG, K={})
    _M[kind] = m; return m


def third(x): return np.concatenate([x[:2], [1 / 3.0]])


def strip(out, words, files):
    """one block: files = [(module, part, names, second exclusion)]"""
    M = modules('strip'); C, LG, SD = M['C'], M['LG'], M['SD']; K = M['ch'][0].KJ; box = json.loads(words); (ea, eb, ek), (sa, sb, sk), (vc, vh, vk) = box
    p0, H = np.array([(ea + eb) / 2.0 ** (ek + 1), (sa + sb) / 2.0 ** (sk + 1), vc / 2.0 ** vk]), np.array([(eb - ea) / 2.0 ** (ek + 1), (sb - sa) / 2.0 ** (sk + 1), vh / 2.0 ** vk])
    seeds = SD.seeds0(p0[1], p0[2]); order = [s[0] for s in seeds]; start = {s[0]: s[1] for s in seeds}; X = {}

    def at(name, part):
        if (name, part) in X: return X[(name, part)]
        if not part:
            x = np.concatenate([start[name][:8], [1 / 3.0]])
            for k in range(1, 17): x, r = K.zero(np.array([p0[0] * k / 16.0, p0[1], p0[2]]), x)
            X[(name, part)] = (p0, H, K.zero(p0, x)[0])
        else:
            p, h, x = at(name, part[:-2]); q, g = C.child(p, h, 'esv'.index(part[-2]), int(part[-1])); X[(name, part)] = (q, g, K.zero(q, x)[0])
        return X[(name, part)]
    for mod, part, names, second in files:
        c = M['ch'][1 if second else 0]; R = []
        for n in sorted(names, key=order.index):
            p, h, x = at(n, part); r, why, _ = C.solve(c, p, h, x, third(x))
            if r is None: raise SystemExit('%s: %s does not hold here: %s' % (mod, n, why))
            R.append((n, r))
        V, kinds = ('VH', 'KDNT.KindsNEHV1') if second else ('V1', 'NTCHART1.KindsNEV1')
        LG.leaf(out, mod, c, [dict(res=dict(r, U=R[0][1]['U']), J='PKC.F_nt', V=V, label=n, ch=c, ex=c.exs[0], mF=c.mF) for n, r in R], kinds, 'PKC.U_nt', 'NT chart on the e-pins, block %s part %s: %s' % (json.dumps(box), part or '-', ', '.join(n for n, _ in R)))


def lower_box(b):
    ea, eb, ek, qa, qb, vc, vh, vk = [int(x) for x in b.split(',')]; sa, sb = qa ** 4, qb ** 4
    return [(ea + eb) / 2.0 ** (ek + 1), (sa + sb) / 2.0 ** 41, vc / 2.0 ** vk], [(eb - ea) / 2.0 ** (ek + 1), (sb - sa) / 2.0 ** 41, vh / 2.0 ** vk]


def near_large(kind, out, words, files):
    M = modules(kind); LG, HS = M['LG'], M['HS']; CH = M['H' if kind == 'near' else 'I']; C = CH.C; p0, H0 = lower_box(words)

    def chart(st):
        if (kind, st) not in M['K']: M['K'][(kind, st)] = CH.chart(st).kernels()
        return M['K'][(kind, st)]
    Z = HS.starts(chart(SETTINGS[0]), p0) if kind == 'near' else M['IS'].starts(chart(SETTINGS[0]), p0)[0]; X = {(n, ''): (p0, H0, x) for n, x in Z.items()}

    def at(name, part):
        if (name, part) not in X:
            p, H, x = at(name, part[:-2]); k = 'esv'.index(part[-2]); h = list(H); h[k] = H[k] / 2; q = list(p); q[k] = p[k] + (1 if part[-1] == '1' else -1) * h[k]; X[(name, part)] = (q, h, HS.follow(chart(SETTINGS[0]).KJ, x, p, q))
        return X[(name, part)]
    for mod, part, names, _ in files:
        st = SETTINGS[1 if mod.endswith('eL0') else 0]; ch = chart(st); R = []
        for n in names:
            q, h, x = at(n, '' if part == 'box' else part); r, why, _ = C.solve(ch, q, h, x, third(x))
            if r is None: raise SystemExit('%s: %s does not hold here: %s' % (mod, n, why))
            R.append((n, r))
        U, J = CH.packs(st); s = 'kind H on the box %s: %s' % (words, ', '.join(names)) if kind == 'near' else 'kind I (inverse unknowns), box %s of the cell %s: %s' % (part or 'whole', words, ', '.join(names))
        if part == 'box': s = 'kind I (inverse unknowns) on the box %s: %s' % (words, ', '.join(names))          # two files have the older head
        LG.leaf(out, mod, ch, [dict(res=dict(r, U=R[0][1]['U']), J=J, V='V1', label=n, ch=ch, ex=ch.exs[0], mF=5) for n, r in R], CH.KIN, U, s)


def cell(out, words, files):
    """one whole cell: files = [(module, part, names, chart of each solution)]"""
    M = modules('cell'); L, CW, LG = M['L'], M['CW'], M['LG']; C = CW.C; e0, e1, v0, v1, i = [int(x) for x in words.split(',')]; lo, hi = np.array([e0 / 1024, ((32 * i - 1) / 1024) ** 4, v0 / 1024]), np.array([e1 / 1024, ((32 * i + 33) / 1024) ** 4, v1 / 1024]); p0, H = (lo + hi) / 2, (hi - lo) / 2; P = tuple(p0); V = {}

    def chart(w, st):
        if (w, st) not in M['K']: M['K'][(w, st)] = CW.chart(w, st).kernels()
        return M['K'][(w, st)]
    for mod, _, names, ws in files:
        st = SETTINGS['ab'.index(re.search(r'([ab])\d+$', mod)[1])]; R = []
        for n, w in zip(names, map(int, ws)):
            if n not in V: V[n] = L.plain(L.setup()[n]['chart'], L.W.carry(n, P, L.W.ROUTES[0]), P)
            x = L.to_ck(CW.WT[w], V[n], P); r, why, _ = C.solve(chart(w, st), p0, H, x, third(x))
            if r is None: raise SystemExit('%s: %s does not hold here: %s' % (mod, n, why))
            R.append((n, w, r))
        LG.leaf(out, mod, chart(0, st), [dict(res=dict(r, U=R[0][2]['U']), J=CW.packs(w, st)[1], V='V4', label=n, ch=chart(w, st), ex=chart(w, st).exs[0], mF=5) for n, w, r in R], CW.KIN, CW.packs(0, st)[0], 'neckTop1: lower neck, cell e %d..%d v %d..%d slab %d (/ 1024), whole cell, zeros %s' % (e0, e1, v0, v1, i, ' '.join(names)))


def task(a):
    import leaf_lines
    out, kind, words, files = a; leaf_lines.SUMS.clear()
    if kind == 'strip': strip(out, words, files)
    elif kind == 'cell': cell(out, words, files)
    else: near_large(kind, out, words, files)
    return len(files), list(leaf_lines.SUMS)


def read(want):
    """the wanted lines of the table, put together by box"""
    B = collections.defaultdict(list); left = set(want)
    for l in open(TABLE, encoding='utf-8'):
        mod, kind, box, part, names, charts, form = l.rstrip('\n').split('\t')
        if mod in left: left.discard(mod); B[(kind, box)].append((mod, part if part != '-' else '', names.split(' '), mod.endswith('H') if kind == 'strip' else charts))
    if left: raise SystemExit('not in the table: ' + ' '.join(sorted(left)[:5]))
    return [(k, b, L[i:i + 8]) for (k, b), L in sorted(B.items()) for i in range(0, len(L), 8)]          # at most eight files of a box for one process at a time


if __name__ == '__main__':
    out, what = sys.argv[1:3]; n = int(sys.argv[3]) if len(sys.argv) > 3 else 1; names = open(what[1:]).read().split() if what.startswith('@') else [what]
    J = [(out, k, b, L) for k, b, L in read({m[:-5] if m.endswith('Facts') else m for m in names})]
    P = mp.get_context('spawn').Pool(n) if n > 1 else None; done = 0
    for k, L in (P.imap_unordered(task, J, chunksize=1) if P else map(task, J)):
        done += k
        for m, x in L: print('%s\t%s' % (m, x), flush=True)
    print(done, 'pairs of texts', file=sys.stderr)
