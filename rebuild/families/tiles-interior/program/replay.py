"""replay.py TREE START OUT THREADS: the exact numbers of a finished plan, computed again from its tree.

TREE  = plan tree (json, gz): for every cell the classes of solutions that are closed on it, each with its chart and start value at the centre of the cell; pairs of close solutions with their ten symmetric coordinates.
START = json: root of the base equation at the centre of every cell (uc), degree of the second layout (dh), coordinates of the groups of two or three close solutions (grp).
OUT   = data file (pickle, gz) in the form of the planner, from which its text writer makes the Lean texts.
With two more arguments AGAIN VARIANT the data file OUT is there already, and only the pairs and groups that AGAIN names (json: list of [cell, labels]) are computed once more, from start values that differ in the last binary digit;
the result goes to OUT.again. (The plan keeps the two members of a pair in ten combined numbers, so their last digit is not known, and one in some hundred pairs then has another last digit than in the proof.)
With VARIANT = classes AGAIN names cells and labels of single classes ({variants: [..], cells: {cell: [labels]}}): each is computed several times, from start values that differ in the last digits and with the other order of the tests. Where a
coefficient lies half-way between two roundings, the last digit of the arithmetic decides, and there are two outcomes; all of them go to OUT.other<k>. With VARIANT = choose AGAIN says which outcome is right
({cell: {label: k}}), and the data file is written with them.
With VARIANT = cells the parameters of every cell are computed several times with values that are moved by a unit of the last digit before the fit: OUT.cells<k> holds the k-th other outcome of every cell, OUT.moves says
which move gave it; START field move ({cell: move}) makes a replay with the outcomes that were chosen.
With VARIANT = order AGAIN is a number k: OUT.order holds the same numbers in the k-th possible order of the cells (function orders).
No search: every class, pair and group is followed over its cell from the start value; the functions are those of the planner (its source is read up to the planning part). The planner went through many editions while the
tiles were made; TILE_EDITION names the one that made this tile (planner/editions/<first 16 digits of its SHA-256>.py), without it the newest is taken.
Last line REPLAY_OK, or REPLAY_OPEN when a class did not close again (named above it)."""
import bisect, gzip, json, multiprocessing as mp, os, pickle, random, re, sys, textwrap, time
HERE = os.path.dirname(os.path.abspath(__file__)); PLANNER = '%s/planner/editions/%s.py' % (HERE, os.environ.get('TILE_EDITION', '-')); PLANNER = PLANNER if os.path.exists(PLANNER) else HERE + '/planner/mmd_planwrite_m77rz.py'; TREE, START, OUT, THREADS = sys.argv[1:5]; AGAIN, VARIANT = (json.load(open(sys.argv[5])), int(sys.argv[6]) if sys.argv[6].isdigit() else sys.argv[6]) if len(sys.argv) > 6 else (None, 0); t00 = time.time()
T = json.load(gzip.open(TREE)); S = json.load(open(START)); T.setdefault('part', '0/1'); part, nparts = T['part'].split('/'); src = open(PLANNER).read(); cut = src.index("if not a.load:\n    import mmd_sharp_v2 as SH")
asked = dict([('--leaf', '20'), ('--bits', '18'), ('--groups', '1')], **dict(zip(*[iter(os.environ.get('TILE_OPTIONS', '').split())] * 2)))          # options of the planner; those that this edition knows are passed on
opts = [v for q in asked.items() if "'%s'" % q[0] in src for v in q]
sys.path[:0] = [HERE + '/planner', HERE + '/engine']; os.environ.setdefault('TILE_ENGINE', HERE + '/engine')
sys.argv = [PLANNER, HERE + '/boxlib', HERE + '/boxes.json', 'none', T['box'].replace('+', 'p').replace('-', 'm'), str(T['j']), part, nparts, os.path.dirname(os.path.abspath(OUT)), 'replay', '--load', 'x'] + opts
fast = re.search(r'^if a\.fast and not a\.load:\n((?:[ \t]+.*\n|\n)+?)(?=\S)', src, re.M)                                     # the fast part; the early editions have none
if not fast:                                                 # their radii hang on every binary digit of the points: Newton and the way of a class over its cell as they were then
    import early_newton, early_track
    early_newton.install(early_track, os.environ.get('TILE_WORK') or os.path.dirname(os.path.abspath(OUT)))          # the same bits in C, if there is a compiler
    early_track.install([HERE + '/boxlib/root/d3np_end/adisc', HERE + '/boxlib/root/d3lean/ptm'])
g = {'__name__': 'planner', '__file__': HERE + '/planner/' + os.path.basename(PLANNER)}; exec(compile(src[:cut], PLANNER, 'exec'), g)
if fast:
    exec(textwrap.dedent(fast.group(1)), g); exec('ENV.killc = killc', g)
    if 'ENV.one_sharp = one_sharp' in src: exec('ENV.one_sharp = one_sharp', g)
    for later in re.findall(r"^if 'ENV' in globals\(\):\n((?:[ \t]+.*\n)+)", src[:cut], re.M): exec(textwrap.dedent(later), g)          # lines that wait for the fast part
exec('from mmpack_v1 import ZC\nimport mmd_pairtube_v8 as PT_', g)


import model_product                                         # the tests in whole numbers in C, if there is a compiler: the same integers in a fifth of the time; TILE_C=0 leaves them to Python
model_product.install(g, os.environ.get('TILE_WORK') or os.path.dirname(os.path.abspath(OUT)))


class Stand:
    """stands for the start data of the search: only the root of the base at the centre of the present cell is ever asked"""
    uc = None
    def root_at(self, *p): return self.uc


STAND = Stand(); g['cx'] = STAND
if fast: g['ENV'].cx = STAND
import numpy as np
import fast_lib_v1 as F
import grp_v3 as GR
a, P, R, E1, CX, SD, PN, SDA, FAST, ENV, Q, ZC, N1 = [g.get(k) for k in ('a', 'P', 'R', 'E1', 'CX', 'SD', 'PN', 'SDA', 'FAST', 'ENV', 'Q', 'ZC', 'N1')]; KITP = ENV.KITP if fast else g['PDA'].kit
NODES = {n['id']: n for n in T['nodes']}; g['NODES'] = NODES; g['RO'] = {}; early = not fast
if fast and getattr(FAST, 'grp', None) is None: FAST.grp, FAST.gfail = GR.Grp3(FAST.X), {}
chunks = lambda s: tuple(s[i:i + 2] for i in range(0, len(s), 2)); cz = lambda v: [complex(*x) for x in v]
KNOWN, TO_CHART = {}, CX.to_chart


def start_of(ch, z0):
    """a start value in the coordinates that the planner hands on; to_chart gives those of the record back bit by bit (1 / (1 / x) is not always x)"""
    f = CX.to_full(ch, z0); KNOWN[tuple(complex(v) for v in f)] = (tuple(ch), list(z0)); return f


def to_chart(full):
    k = KNOWN.get(tuple(complex(v) for v in full)); return (k[0], list(k[1])) if k else TO_CHART(full)


CX.to_chart = to_chart


def unsym(w, s):
    """the two chart points of a pair from its ten symmetric coordinates"""
    S_, D_ = w[1], np.sqrt(w[1] * w[1] + 4 * w[0]); out = []
    for t in ((S_ + D_) / 2, (S_ - D_) / 2):
        z, k_ = [0] * 5, 2; z[s] = t
        for k in range(5):
            if k != s: z[k] = w[k_] + w[k_ + 1] * t; k_ += 2
        out.append(z)
    return out


def members(x):
    """the solutions of a group (full values at the centre) from the coordinates of the group there"""
    k, s, w = x['k'], x['sep'], [complex(int(p[0]), int(p[1])) / 2.0 ** 60 for p in x['cen']]; tau = complex(*[int(v) / 2.0 ** 60 for v in x['tau']]); out = []
    for t in np.roots([1.0] + [-w[i] for i in range(k - 1, -1, -1)]):
        z, j = [0] * 5, k; z[s] = t + tau
        for q in range(5):
            if q != s: z[q] = sum(w[j + i] * t ** i for i in range(k)); j += k
        out.append(np.array(CX.to_full(tuple(x['chart']), z)))
    return out


def root(ck, ents):
    """the root of the base at the centre of the cell that belongs to the start values: the planner took it as the root finder gives it, without a Newton step (way 0); for strips with a root of their own it
    followed the root from the centre of the strip in sixteen steps (way 1, START field way)"""
    pc = (ck[0] / Q, ck[1] / Q, (ck[3] + ck[4]) / 2 / Q); L = []
    for u in E1.roots_at(*pc):
        try:
            u = complex(u); E1.setup_chart(P, R, E1.chart_T(ck[0], ck[1], ck[2], ck[3] / Q, ck[4] / Q, u), 6, N=16); b = P.base(0.0, 0.0); e = 0.0
            for sy, z0 in ents: e = max(e, float(F.newton_b(sy(), [np.full((1, 1), v, dtype=complex) for v in z0], [np.asarray(v).reshape(1, -1)[:, :1] for v in b], 1)[1][0]))
        except Exception: e = 1e9
        L.append((e, u))
    L.sort(key=lambda t: t[0]); u = L[0][1]
    if S.get('way') == 1:
        b = T['mbox']; m = (b[0] / Q, b[1] / Q, 0.5 * (T['trange'][0] + T['trange'][1])); F1 = [complex(E1.follow(*m, complex(r), np.array([pc[0]]), np.array([pc[1]]), np.array([pc[2]]), steps=16)[0]) for r in E1.roots_at(*m)]; u = min(F1, key=lambda x: abs(x - u))
    return u, L[0][0], L[1][0]


GRID = np.array([(200 + 5 * k) / 1000 for k in range(161)])          # T^(1/3) of the start data of the search
BOX = E1.load_box(HERE + '/boxes.json', T['box'])


def exact_root(ck, uc):
    """the root uc of the base at the centre of a cell once more, with the last digits of the search: there it was followed (function root_at of the planner) from a fixed point over the centre of the box of masses, T = .2^3, in the early
    editions from the nearest point of GRID. The last step ends beside the centre by a unit of the last digit now and then, and the radii of the early editions, a few rounded parameters and tests of the others hang on that"""
    pc = (ck[0] / Q, ck[1] / Q, (ck[3] + ck[4]) / 2 / Q); C = object.__new__(CX.Ctx); C.m1c, C.m2c = BOX['m1q'] / Q, BOX['m2q'] / Q; L = []; i = 0
    if 'T02' not in CX.Ctx.root_at.__code__.co_names: i = int(np.argmin(np.abs(GRID ** 3 - pc[2])))
    T0 = float((GRID ** 3)[i]) if i else float(GRID[0]) ** 3
    for r in E1.roots_at(C.m1c, C.m2c, T0):
        C.T02, C.u02, C.S = T0, r, dict(t=GRID, a={i: complex(r) ** 2})
        try:
            if 'def _root_c(' in src and T.get('mbox') and T['mbox'][:3] != [BOX[k] for k in ('m1q', 'm2q', 'hq')]:          # strips in three of the editions: at the centre of the box first, then across the masses
                L.append(complex(E1.follow(C.m1c, C.m2c, pc[2], C.root_at(C.m1c, C.m2c, pc[2]), np.array([pc[0]]), np.array([pc[1]]), np.array([pc[2]]), steps=32)[0]))
            else: L.append(complex(C.root_at(*pc)))
        except RuntimeError: pass
    u = min(L, key=lambda v: abs(v - uc)) if L else uc
    return u if abs(u - uc) < 1e-9 * max(1.0, abs(uc)) else uc


def shifted(L, v):
    """start values for the variant v: the members in another order and moved by some units of the last binary digit"""
    if not v: return L
    e = 2.0 ** -52; f = [1.0, 1 + e, 1 - e / 2, 1 + 2 * e, 1 - e, 1 + 3 * e, 1 - 3 * e / 2]; L = L[v % len(L):] + L[:v % len(L)]
    return [[z * f[(v // 2 + 3 * m + q) % 7] for q, z in enumerate(x)] for m, x in enumerate(L)]


def by_split(c, r):
    """a pair whose plain test failed: the parameters are split for the test, in the first chart where that works"""
    tried = set()
    for ch, s, zt in ([(tuple(r['chart']), r['sep'], r['zt'])] + [(tuple(ch), s, zt) for _, ch, s, zt in (r.get('alts') or [])])[:getattr(sys.modules[type(FAST).__module__], 'SPLITMORE', 1)]:
        if (ch, s) in tried: continue
        tried.add((ch, s))

        def after(cen, rad, ch=ch, s=s, zt=zt): kd = ENV.PDB.kill(ch, s, cen, rad, c['PINS'], c['kl'], c['kh'])[0]; return kd if kd is not None else ENV.pair_split(c, ch, s, cen, rad, zt)[0]
        try: t = SDA.tube(c['ly'], ENV.KITP.system(ch, s), zt, c['PINS'], c['H'], after)[0]
        except Exception: t = None
        if t is not None: return dict(r, chart=ch, sep=s, zt=zt, ok=True, done=t)
    return r


def pair(c, cc, p, v):
    cc.grid(16); P.G['pins_r'] = {1.0: c['PINS']}
    two = shifted([CX.to_full(chunks(p['chart']), x) for x in unsym(cz(p['w0']), p['sep'])], v); r = FAST.pair_(cc, *two) if hasattr(FAST, 'pair_') else cc.pair(*[list(z) for z in two], FAST.dh)          # the oldest fast parts have it at the cell
    if not r['ok'] and r.get('why') == 'kill' and r.get('zt') is not None and getattr(ENV, 'pair_split', None): r = by_split(c, r)
    assert r['ok'], str(r.get('why')); ch, s = tuple(r['chart']), r['sep']
    t, w = (r['done'], None) if r.get('done') is not None else SDA.tube(c['ly'], ENV.KITP.system(ch, s), r['zt'], c['PINS'], c['H'], lambda cen, rad: ENV.PDB.kill(ch, s, cen, rad, c['PINS'], c['kl'], c['kh'])[0]); assert t is not None, str(w)
    q = dict(chart=ch, sep=s, cen=t['cen'], rad=t['rad'], Y=t['Y'], level=t['level'], maxB=t['maxB'], sharp=True, **t['kill']); q.update(i=p['i'], k=p['k']); return q


def group(c, cc, x, v):
    cc.grid(16); P.G['pins_r'] = {1.0: c['PINS']}; q, w = FAST.grp.tube(c, [np.array(z) for z in shifted([list(z) for z in (x.get('full') or members(x))], v)], cc.N, cc=cc); assert q is not None, str(w)
    q['labels'] = [int(k) for k in x['labels']]; return q


def centre(ck): return ck[0] / Q, ck[1] / Q, (ck[3] + ck[4]) / 2 / Q


def signs(nid):
    """solutions of a cell that tell its root of the base: single classes, pairs, groups"""
    nd = NODES[nid]; L = [(lambda ch=chunks(v[0]): P.system_for(ch), cz(v[1])) for v in list(nd['z'].values())[:5]] or [(lambda p=p: KITP.system(chunks(p['chart']), p['sep']), cz(p['w0'])) for p in nd['pairs'][:3]]
    return L or [(lambda ch=ch: P.system_for(ch), z0) for x in (S['grp'].get(str(nid)) or [])[:2] for ch, z0 in [TO_CHART(m) for m in members(x)]]


def root_of_neighbour(nid):
    """the root of a cell that holds only groups whose coordinates are lost, followed from the nearest cell that tells its own"""
    me = NODES[nid]['cell']; to = centre(me); near = lambda q: max(abs(q[0] - me[0]) / me[2], abs(q[1] - me[1]) / me[2]) + abs(q[3] + q[4] - me[3] - me[4]) / (me[4] - me[3])
    for n in sorted(NODES.values(), key=lambda n: near(n['cell'])):
        k = signs(n['id']) if n['id'] != nid and (n['z'] or n['pairs'] or S['grp'].get(str(n['id']))) else None
        if k:
            try: return complex(E1.follow1(*centre(n['cell']), root(n['cell'], k)[0], *to))
            except RuntimeError: continue
    raise RuntimeError('no root for cell %s' % nid)


def brought(nid, uc, labs):
    """the solutions of a group whose coordinates are not in the record. They are known in other cells, as single classes or as the same group, and are followed from the nearest of these cells to the centre of this one with the function of the
    planner; which of them is which does not matter for a group"""
    me = NODES[nid]['cell']; to = centre(me); far = []; C = object.__new__(CX.Ctx); C.P = P; labs = sorted(int(v) for v in labs)
    for j, n in NODES.items():
        k = 1 if all(str(v) in n['z'] for v in labs) else 2 if any(sorted(int(v) for v in x['labels']) == labs for x in S['grp'].get(str(j)) or []) else 0
        if k and j != nid: q = n['cell']; far.append((max(abs(q[0] - me[0]) / me[2], abs(q[1] - me[1]) / me[2]) + abs(q[3] + q[4] - me[3] - me[4]) / (me[4] - me[3]) + (k == 1) * 0.5, j, k))
    for _, j, k in sorted(far)[:16]:
        n = NODES[j]; at = centre(n['cell']); z = {int(q): (chunks(v[0]), cz(v[1])) for q, v in n['z'].items() if int(q) in labs}; other = S['grp'].get(str(j)) or []
        F = [CX.to_full(*z[v]) for v in labs] if k == 1 else members([x for x in other if sorted(int(v) for v in x['labels']) == labs][0]); u_ = S['uc'].get(str(j))
        try:
            u = complex(*u_) if u_ else exact_root(n['cell'], root(n['cell'], signs(j))[0])
            if abs(complex(E1.follow1(*at, u, *to)) - uc) > 1e-6 * abs(uc): continue
            for steps in (8, 48):
                G = [C.move_class(list(f), at, u, to, n0=steps) for f in F]
                if all(ok for _, ok in G) and all(max(abs(a_ - b) for a_, b in zip(G[x][0], G[y][0])) > 1e-7 for x in range(len(G)) for y in range(x)): return [list(f) for f, _ in G]
        except (RuntimeError, np.linalg.LinAlgError, ZeroDivisionError): continue
    return None


def groups_of(nid, uc):
    """start values of the groups of a cell, in the order of the tree"""
    have = {tuple(sorted(int(v) for v in x['labels'])): x for x in S['grp'].get(str(nid)) or []}; out = []
    for y in NODES[nid].get('groups') or []:
        k = tuple(sorted(int(v) for v in y['labels'])); x = have.get(k)
        out.append(x if x is not None else dict(labels=y['labels'], full=brought(nid, uc, k)))
    return out


T3, MOVE = P.taylor3, [0, None]


def taylor3(v, N, d):
    """the fit of a polynomial to values on the torus. With MOVE > 0 the coefficients of the start polynomials of reciprocals are moved by a fraction of the last digit; the second fit of a cell is the root of the base itself and stays"""
    C, t = T3(v, N, d)
    if MOVE[0]:
        if MOVE[1] is None: MOVE[1] = [0, np.random.Generator(np.random.PCG64(MOVE[0]))]
        MOVE[1][0] += 1; r = MOVE[1][1]; e = (2.0 ** -54 if MOVE[0] < 13 else 2.0 ** -52) * float(np.max(np.abs(v)))
        if MOVE[1][0] != 2: C = {k: x + e * (r.uniform(-1, 1) + 1j * r.uniform(-1, 1)) for k, x in C.items()}
    return C, t


def pins_of(nid, move):
    """the parameters of a cell, with a move"""
    MOVE[:] = [move, None]
    try: return g['cell_pins'](nid)
    finally: MOVE[:] = [0, None]


P.taylor3 = taylor3


def cell_of(nd, uc, full=None):
    ck = nd['cell']; return dict(m1q=ck[0], m2q=ck[1], hq=ck[2], T0q=ck[3], T1q=ck[4], lev=nd['lev'], par=nd['par'], uc=uc, pc=(ck[0] / Q, ck[1] / Q, (ck[3] + ck[4]) / 2 / Q), full=full or {})


def once_more(a_):
    """one cell of the finished data: the named pairs and groups again"""
    nid, c, uc, L = a_; nd = NODES[nid]; STAND.uc = uc; SD.DH = c['dh']; PN.NG[SD.DH] = 2 * SD.DH + 4; E1.setup_chart(P, R, E1.chart_T(*nd['cell'][:3], nd['cell'][3] / Q, nd['cell'][4] / Q, uc), 6, N=PN.NG[6]); cc = FAST.cell(c, cell_of(nd, uc)); n = 0
    for lab in L:
        try:
            for j, p in enumerate(nd['pairs']):
                if [p['i'], p['k']] == lab: c['pairs'][j] = pair(c, cc, p, VARIANT); n += 1
            for j, x in enumerate(groups_of(nid, uc) if L and nd.get('groups') else []):
                if [int(v) for v in x['labels']] == lab: c['groups'][j] = group(c, cc, x, VARIANT); n += 1
        except Exception as y: print('NODE', nid, lab, type(y).__name__, str(y)[:80])
    return nid, ZC(c), n


def node(nid):
    nd = NODES[nid]; ck = nd['cell']; t0 = time.process_time(); bad = []
    if not (nd.get('closed') or nd.get('pairs') or nd.get('groups')): return nid, None, [], None, [], 0.0
    z = {int(k): (chunks(v[0]), cz(v[1])) for k, v in nd['z'].items()}; u_ = S['uc'].get(str(nid))
    if u_: uc = complex(*u_)
    else:
        known = signs(nid)
        if known:
            uc, e0, e1 = root(ck, known)
            if not (e0 < 1e-6 and e1 > 1e3 * e0): bad.append('root of the base not clear: %.1e %.1e' % (e0, e1))
        else: uc = root_of_neighbour(nid)
    if S.get('way') != 1 and not S.get('plain'): uc = exact_root(ck, uc)
    STAND.uc = uc; g['RO'][nid] = g['rough_of'](ck, uc) if g['rough_of'].__code__.co_argcount > 1 else g['rough_of'](ck); SD.DH = S['dh'].get(str(nid)) or (a.dh if (ck[4] - ck[3]) / Q >= getattr(a, 'wide', 0) else min(10, a.dh)); PN.NG[SD.DH] = 2 * SD.DH + 4
    c, why = pins_of(nid, int((S.get('move') or {}).get(str(nid), 0)))
    if c is None: return nid, None, [], g['RO'][nid], ['pins ' + str(why)], 0.0
    c['dh'] = SD.DH; c.update(sings=[], pairs=[], groups=[], nosep=[], nid=nid)
    if early: return early_node(nid, nd, c, t0, bad)
    KNOWN.clear(); cell = cell_of(nd, uc, {k: start_of(ch, z0) for k, (ch, z0) in z.items()})
    X = (getattr(FAST, 'batch_', None) or FAST.try_batch)(nid, c, cell, list(nd['closed'])) if nd['closed'] else {}
    if not nd['closed']: FAST.cc = FAST.cell(c, cell)
    cc = FAST.cc; tubes = []
    for k in nd['closed']:
        t = X[k]['t']
        if t is None: bad.append('class %d %s' % (k, X[k].get('why')))
        else: (c['sings'] if 'sing' in t else tubes).append(t)
    for p in nd['pairs']:
        try: c['pairs'].append(pair(c, cc, p, 0))
        except Exception as x: bad.append('pair %d %d %s %s' % (p['i'], p['k'], type(x).__name__, str(x)[:80]))
    for x in groups_of(nid, uc):
        if 'full' in x and not x['full']: bad.append('group %s no start values' % '+'.join(map(str, x['labels']))); continue
        try: c['groups'].append(group(c, cc, x, 0))
        except Exception as y: bad.append('group %s %s %s' % ('+'.join(map(str, x['labels'])), type(y).__name__, str(y)[:80]))
    c['nosep'] = [(tubes[x]['label'], tubes[y]['label']) for y in range(len(tubes)) for x in range(y) if not N1.pair_ok(tubes[x], tubes[y], {0: c['ly'], 1: c['ly']})]
    return nid, ZC(c), ZC(tubes) if tubes else [], g['RO'][nid], bad, round(time.process_time() - t0, 1)


def early_node(nid, nd, c, t0, bad):
    """one cell with an early edition: class after class, the classical tube first, then the one with a sharp residual"""
    tubes = []
    for k in nd['closed']:
        z = nd['z'][str(k)]; t, why = g['one'](c, k, z)
        if t is None and why != 'nz': t, why = g['one_sharp'](nid, c, k, z)
        if t is None: bad.append('class %d %s' % (k, why))
        else: (c['sings'] if 'sing' in t else tubes).append(t)
    for p in nd['pairs']:
        q, why = g['pair_sharp'](nid, c, p, chunks(p['chart']))
        if q is None: bad.append('pair %d %d %s' % (p['i'], p['k'], why))
        else: q.update(i=p['i'], k=p['k']); c['pairs'].append(q)
    if nd.get('groups'): bad.append('groups in an early edition')
    c['nosep'] = [(tubes[x]['label'], tubes[y]['label']) for y in range(len(tubes)) for x in range(y) if not N1.pair_ok(tubes[x], tubes[y], {0: c['ly'], 1: c['ly']})]
    return nid, ZC(c) if tubes or c['sings'] or c['pairs'] else None, ZC(tubes) if tubes else [], g['RO'][nid], bad, round(time.process_time() - t0, 1)


LEAF = getattr(FAST, 'leaf', None); CHK = getattr(FAST, 'chk', None)


def moved(z, v):
    """a start value moved by some units of the last digit (by some hundred for the later variants)"""
    r = random.Random(1000 * v + 7); e = (12 if v < 6 else 500) * 2.0 ** -52; return [complex(x) * (1 + e * complex(r.uniform(-1, 1), r.uniform(-1, 1))) for x in z]


KIND, TEST = getattr(FAST, 'kind', None), [0, False]


def kind(ch, K, rad, cc, D, keep=False):
    """the test that shows that no solution in a tube is to be excluded: the planner takes the first of five that passes. The editions did not all ask for the same margin, so with TEST the next one is taken, or none (then a tree of tests)"""
    out, dat = KIND(ch, K, rad, cc, D, True)
    if D == 6 and TEST[0] or D != 6 and TEST[1]:
        kl, kh, out = cc.kl / 1024.0, cc.kh / 1024.0, []
        for C, e in dat:
            L = []
            for kd, p, er, sided in [(2, kl * kl * C[2] - C[3], kl * kl * e[2] + e[3], 1)] + ([(3, C[3] - kh * kh * C[2], kh * kh * e[2] + e[3], 1)] if kh else []) + [(0, C[0], e[0], 0), (1, C[1], e[1], 0), (4, C[4], e[4], 1)]:
                c0 = p[0, 0, 0]
                if (c0 if sided else abs(c0)) > 1.02 * (float(np.abs(p).sum()) - abs(c0) + er) + 1e-15: L.append(kd)
            out.append(L[TEST[0]] if D == 6 and len(L) > TEST[0] else None)
    return (out, dat) if keep else out


if KIND is not None and KIND.__code__.co_argcount > 6: FAST.kind = kind


def classes_again(a_):
    """all outcomes of single classes of one cell; {label: [other outcomes]}"""
    nid, uc, dh, labs, have, before = a_; nd = NODES[nid]; ck = nd['cell']; STAND.uc = uc; g['RO'][nid] = g['rough_of'](ck, uc) if g['rough_of'].__code__.co_argcount > 1 else g['rough_of'](ck); SD.DH = dh; PN.NG[SD.DH] = 2 * SD.DH + 4
    c, why = pins_of(nid, int((S.get('move') or {}).get(str(nid), 0))); c['dh'] = SD.DH; z = {k: (chunks(nd['z'][str(k)][0]), cz(nd['z'][str(k)][1])) for k in labs}; KNOWN.clear(); full = {k: start_of(*v) for k, v in z.items()}
    out = {k: list(before.get(k, [])) for k in labs}; seen = {k: {repr(sorted(t.items(), key=str)) for t in [have[k]] + out[k]} for k in labs}
    for v in AGAIN['variants']:                              # from 101 on: the start as it is, but another test; 0: the start as it is, 7: a moved start with the other number of leaves; all others: moved starts
        c.update(sings=[], pairs=[], groups=[], nosep=[], nid=nid)
        try:
            if early:
                g['TRK'].clear(); X = {}
                for k in labs if 0 < v < 100 else ():
                    zz = [nd['z'][str(k)][0], [[x.real, x.imag] for x in moved(z[k][1], v)]]; t, w = g['one'](c, k, zz)
                    if t is None and w != 'nz': t, w = g['one_sharp'](nid, c, k, zz)
                    X[k] = dict(t=t)
            else:
                FAST.cc_nid = None; FAST.leaf = 1 if v in (0, 7) and LEAF else LEAF; TEST[:] = {101: (1, False), 102: (2, False), 103: (9, False), 105: (9, True)}.get(v, (0, False))
                if CHK is not None: FAST.chk = 1 if v in (5, 9, 10) else CHK
                X = (getattr(FAST, 'batch_', None) or FAST.try_batch)(nid, c, cell_of(nd, uc, {k: np.array(moved(full[k], v)) if 0 < v < 100 else full[k] for k in labs}), list(labs)); TEST[:] = 0, False
                if v == 104:                                 # the same tubes with the test of the exact part
                    for x in X.values():
                        t = x.get('t'); q = ENV.PDA.qkill(() if t['key'] == 'H' else chunks(t['key']), t['cenD'], t['rad'], c['PINS'], c['kl'], c['kh']) if t and 'sing' in t else None
                        if q is not None: x['t'] = dict(t, sing=q)
        except Exception as x: print('NODE', nid, 'again', v, type(x).__name__, str(x)[:80]); continue
        for k in labs:
            t = (X.get(k) or {}).get('t'); q = t and repr(sorted(t.items(), key=str))
            if t is not None and q not in seen[k]: seen[k].add(q); out[k].append(t)
    if not early: FAST.leaf, FAST.chk = LEAF, CHK
    return nid, out


def with_classes(r, new):
    """one entry of the data file with other outcomes of some classes"""
    nid, c, tubes = r[0], r[1], list(r[2] or []); o = {int(k): i for i, k in enumerate(NODES[nid]['closed'])}; A = {t['label']: t for t in tubes + list(c['sings'])}; A.update(new); L = sorted(A.values(), key=lambda t: o.get(t['label'], 999))
    c['sings'] = [t for t in L if 'sing' in t]; tubes = [t for t in L if 'sing' not in t]; c['nosep'] = [(tubes[x]['label'], tubes[y]['label']) for y in range(len(tubes)) for x in range(y) if not N1.pair_ok(tubes[x], tubes[y], {0: c['ly'], 1: c['ly']})]
    return (nid, ZC(c), ZC(tubes) if tubes else []) + tuple(r[3:])


def cell_again(a_):
    """the parameters of a cell with moved values: [(move, parameters)] of all outcomes that differ from the one in the data file and from each other"""
    nid, uc, dh, have = a_; ck = NODES[nid]['cell']; seen, out = {have}, []; STAND.uc = uc; g['RO'][nid] = g['rough_of'](ck, uc) if g['rough_of'].__code__.co_argcount > 1 else g['rough_of'](ck); SD.DH = dh; PN.NG[SD.DH] = 2 * SD.DH + 4
    for v in range(*AGAIN['moves']):
        try: c, why = pins_of(nid, v)
        except Exception: c = None
        if c is None: continue
        c['dh'] = dh; k = marks(c)
        if k not in seen: seen.add(k); out.append((v, ZC(c)))
    return nid, out


def runs(nodes):
    """the order in which the planner kept its cells decides between cells that begin at the same place (a cell and its first half). A tile was planned in one run, or in a first run and later ones that shared the open
    cells among several processes: process k numbers its cells from (last number so far) + 1 + 200000 k. A later run stands before the earlier ones, in it the processes one after the other. Returned: the numbers in
    blocks without a jump, the first numbers of the later runs, and further places where a later run may begin (the first number of a process can be missing, and a later run of one process shows only in the depth of
    the cells, because every run takes the largest cell first)"""
    X = {n['id']: n for n in nodes}; ids = sorted(X); L = [[ids[0]]]; D = {}; sure, maybe = [], []
    for i in ids:                                            # depth; a cell can have a smaller number than its parent, when another process took it over
        way = []
        while i not in D and i in X: way.append(i); i = X[i]['par']
        for j in reversed(way): o = X.get(X[j]['par']); D[j] = 0 if o is None else D[o['id']] + (1 if o['cell'][2] == X[j]['cell'][2] else 2)
    for a_, b in zip(ids, ids[1:]):
        if b - a_ > 60000: L.append([b])
        else: L[-1].append(b)
    rest = [q[0] % 200000 for q in L]; low = list(rest)
    for k in range(len(low) - 2, -1, -1): low[k] = min(low[k], low[k + 1])
    top = [-1]
    for i in ids: top.append(max(top[-1], X[i]['par']))
    can = lambda c: top[bisect.bisect_left(ids, c)] < c      # no cell of an earlier run has its parent in a later one
    for k in range(1, len(L)):
        if k > 1 and low[k] <= rest[k - 1]: continue
        c = L[k - 1][0] - rest[k - 1] + low[k]; old, new = [i for i in L[k - 1] if i < c], [i for i in L[k - 1] if i >= c]
        if k > 1 and not can(c): continue
        if k == 1 or old and sum(v == low[k] for v in low[k:]) > 1 or new and old and D[new[0]] < D[old[-1]]: sure.append(c)
        elif old: maybe.append(c)
    first = min(sure) if sure else ids[-1] + 1; maybe += [b for a_, b in zip(ids, ids[1:]) if b < first and D[b] < D[a_]] + [b for a_, b in zip(L[-1], L[-1][1:]) if len(L) > 1 and D[b] < D[a_] and can(b)]
    return L, sorted(set(sure)), sorted(set(maybe) - set(sure))


def in_order(L, cuts):
    r, out, cuts = 0, [], sorted(cuts)
    for i in [i for q in L for i in q]:
        while r < len(cuts) and i >= cuts[r]: r += 1
        out.append((-r, (i - cuts[r - 1]) // 200000 if r else 0, i))
    return [i for _, _, i in sorted(out)]


def orders(nodes, most=8):
    """the orders that are possible, the most probable one first; two that agree on all cells that begin at the same place count once"""
    from itertools import combinations
    L, sure, maybe = runs(nodes); G = {}; out, seen = [], set()
    for n in nodes:
        if n['closed'] or n['pairs'] or n.get('groups'): G.setdefault((n['cell'][3],) + tuple(n['cell'][:3]), []).append(n['id'])
    G = [v for v in G.values() if len(v) > 1]
    def new(cuts):
        o = in_order(L, cuts); at = {i: k for k, i in enumerate(o)}; k = tuple(tuple(sorted(v, key=at.get)) for v in G)
        if k in seen: return False
        seen.add(k); out.append(o); return True
    new(sure); one = [m for m in maybe if len(out) < most and new(sure + [m])]
    for k in (2, 3):
        for q in combinations(one[:6], k):
            if len(out) < most: new(sure + list(q))
    return out


def marks(c):
    """what the files X, P and H print of a cell"""
    plain = lambda v: [plain(x) for x in v] if isinstance(v, (list, tuple)) else {k: plain(x) for k, x in v.items()} if isinstance(v, dict) else v if isinstance(v, (int, str)) else None
    return repr([plain(c['PINS']), plain(c['H'])])


def near_half(a_):
    """the numbers of the rough tube of a cell that lie close to the middle between two whole numbers: [place, step to the other one]"""
    nid, uc = a_; L = []; ck = NODES[nid]['cell']; STAND.uc = uc; g['round'] = lambda x: (L.append(float(x)), round(x))[1]
    try: g['rough_of'](ck, uc) if g['rough_of'].__code__.co_argcount > 1 else g['rough_of'](ck)
    finally: del g['round']
    return nid, [[i, 1 if x > round(x) else -1] for i, x in enumerate(L[-8:]) if abs(abs(x - round(x)) - 0.5) < 0.02]


if __name__ == '__main__' and VARIANT == 'half':
    D = pickle.load(gzip.open(OUT, 'rb'))
    with mp.get_context('fork').Pool(int(THREADS)) as pool: A = dict(pool.map(near_half, [(i, D['RO'][i]['uc']) for i in map(int, AGAIN)], chunksize=1))
    json.dump({str(i): v for i, v in A.items() if v}, open(OUT + '.half', 'w')); print('HALF_OK'); sys.exit(0)
if __name__ == '__main__' and VARIANT == 'rough':
    D = pickle.load(gzip.open(OUT, 'rb'))
    for i, L in AGAIN.items():
        for k, d in L: D['RO'][int(i)]['I'][k] += d
    D['RES'] = [(r[0], ZC(r[1]) if r[1] is not None else None, ZC(r[2]) if r[2] else []) + tuple(r[3:]) for r in D['RES']]; pickle.dump(D, gzip.open(OUT, 'wb', 1), protocol=5); print('ROUGH_OK'); sys.exit(0)
if __name__ == '__main__' and VARIANT == 'order':
    D = pickle.load(gzip.open(OUT, 'rb')); C = orders(T['nodes']); print('ORDER_%s %d of %d' % ('OK' if AGAIN < len(C) else 'END', AGAIN, len(C)))
    if AGAIN < len(C):
        at = {i: k for k, i in enumerate(C[AGAIN])}; D['RES'] = [(r[0], ZC(r[1]) if r[1] is not None else None, ZC(r[2]) if r[2] else []) + tuple(r[3:]) for r in sorted(D['RES'], key=lambda r: at[r[0]])]
        pickle.dump(D, gzip.open(OUT + '.order', 'wb', 1), protocol=5)
    sys.exit(0)
if __name__ == '__main__' and VARIANT == 'cells':
    D = pickle.load(gzip.open(OUT, 'rb')); J = [(r[0], D['RO'][r[0]]['uc'], r[1]['dh'], marks(r[1])) for r in D['RES'] if r[1] is not None and r[0] in set(AGAIN['cells'])]
    with mp.get_context('fork').Pool(int(THREADS)) as pool: A = dict(pool.map(cell_again, J, chunksize=1))
    most = max([len(v) for v in A.values()] + [0]); json.dump({str(i): [0] + [u for u, _ in v] for i, v in A.items()}, open(OUT + '.moves', 'w'))
    own = ('sings', 'pairs', 'groups', 'nosep', 'nid')
    for k in range(most):
        E = pickle.load(gzip.open(OUT, 'rb')); E['RES'] = [(r[0], ZC(dict(A[r[0]][k][1], **{q: r[1][q] for q in own if q in r[1]})) if len(A.get(r[0], [])) > k else ZC(r[1]) if r[1] is not None else None, ZC(r[2]) if r[2] else []) + tuple(r[3:]) for r in E['RES']]
        pickle.dump(E, gzip.open('%s.cells%d' % (OUT, k + 1), 'wb', 1), protocol=5)
    print('CELLS_OK outcomes %d, cells %d, with another outcome %d, %.0f s' % (most, len(J), sum(bool(v) for v in A.values()), time.time() - t00)); sys.exit(0)
if __name__ == '__main__' and VARIANT == 'classes':
    D = pickle.load(gzip.open(OUT, 'rb')); J = []; old = pickle.load(gzip.open(OUT + '.outcomes', 'rb')) if os.path.exists(OUT + '.outcomes') else {}; A = {}
    for r in D['RES']:
        if r[1] is None: continue
        h = {t['label']: t for t in list(r[2] or []) + list(r[1]['sings'])}; L = [k for k in AGAIN['cells'].get(str(r[0]), []) if k in h]
        for i in range(0, len(L), 12): J.append((r[0], D['RO'][r[0]]['uc'], r[1]['dh'], L[i:i + 12], {k: h[k] for k in L[i:i + 12]}, old.get(r[0], {})))
    with mp.get_context('fork').Pool(int(THREADS)) as pool:
        for i, o in pool.imap_unordered(classes_again, J, chunksize=1): A.setdefault(i, {}).update(o)
    most = max([len(v) for o in A.values() for v in o.values()] + [0]); pickle.dump(A, gzip.open(OUT + '.outcomes', 'wb', 1), protocol=5)
    for k in range(most):
        E = pickle.load(gzip.open(OUT, 'rb')); E['RES'] = [with_classes(r, {l: v[k] for l, v in A[r[0]].items() if len(v) > k}) if r[0] in A and any(len(v) > k for v in A[r[0]].values()) else (r[0], ZC(r[1]) if r[1] is not None else None, ZC(r[2]) if r[2] else []) + tuple(r[3:]) for r in E['RES']]
        pickle.dump(E, gzip.open('%s.other%d' % (OUT, k + 1), 'wb', 1), protocol=5)
    print('OTHER_OK outcomes %d, classes asked %d, with another outcome %d, %.0f s' % (most, sum(len(j[3]) for j in J), sum(bool(v) for o in A.values() for v in o.values()), time.time() - t00)); sys.exit(0)
if __name__ == '__main__' and VARIANT == 'choose':
    D = pickle.load(gzip.open(OUT, 'rb')); A = pickle.load(gzip.open(OUT + '.outcomes', 'rb'))
    D['RES'] = [with_classes(r, {int(l): A[r[0]][int(l)][k - 1] for l, k in AGAIN[str(r[0])].items() if k}) if str(r[0]) in AGAIN else (r[0], ZC(r[1]) if r[1] is not None else None, ZC(r[2]) if r[2] else []) + tuple(r[3:]) for r in D['RES']]
    pickle.dump(D, gzip.open(OUT + '.chosen', 'wb', 1), protocol=5); print('CHOSEN_OK'); sys.exit(0)
if __name__ == '__main__' and AGAIN is not None:
    D = pickle.load(gzip.open(OUT, 'rb')); W = {}
    for n, lab in AGAIN: W.setdefault(n, []).append(lab)
    with mp.get_context('fork').Pool(int(THREADS)) as pool: A = pool.map(once_more, [(r[0], r[1], D['RO'][r[0]]['uc'], W[r[0]]) for r in D['RES'] if r[0] in W], chunksize=1)
    N = {n: c for n, c, k in A}; D['RES'] = [(r[0], N.get(r[0], r[1])) + tuple(r[2:]) for r in D['RES']]; pickle.dump(D, gzip.open(OUT + '.again', 'wb', 1), protocol=5); print('AGAIN_OK variant %d, pairs and groups %d of %d, %.0f s' % (VARIANT, sum(k for n, c, k in A), len(AGAIN), time.time() - t00))
elif __name__ == '__main__':
    ids = orders(T['nodes'], 1)[0]
    with mp.get_context('fork').Pool(int(THREADS)) as pool: A = pool.map(node, ids, chunksize=1)
    bad = [(i, x) for i, c, t, r, b, cpu in A for x in b]; CPU = sum(x[5] for x in A)
    pickle.dump(dict(TREE=T, NODES=NODES, RO={i: r for i, c, t, r, b, cpu in A if r is not None}, RES=[(i, c, t, {}, cpu) for i, c, t, r, b, cpu in A], unresolved=[], CPU=CPU, TEND=0.0, SHAPLAN=g['SHA']), gzip.open(OUT, 'wb', 1), protocol=5)
    for i, x in bad[:40]: print('NODE', i, x)
    print('REPLAY_%s cells %d classes %d pairs %d groups %d, processor %.0f s, %.0f s' % ('OPEN' if bad else 'OK', len(ids), sum(len(n['closed']) for n in T['nodes']), sum(len(n['pairs']) for n in T['nodes']), sum(len(n.get('groups') or []) for n in T['nodes']), CPU, time.time() - t00))
