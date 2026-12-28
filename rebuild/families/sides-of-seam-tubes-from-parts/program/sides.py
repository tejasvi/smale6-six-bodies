#!/usr/bin/env python3
"""sides.py MODULE OUT, or sides.py --many NAMES OUT LANES (NAMES = a file with module names, or the word all): writes the Lean text of MODULE to OUT/<its path>.lean.

Input is one line of data/sides.jsonl.xz: the finished tube (chart, box, root, degrees), the edition of the writer, the kind of processor whose last digits the text has, and for every closed side its parts: the halvings that lead to the
part, the orders of its certificate, and the tree of cuts with one number for every leaf.  From this the certificate of the finished tube is made again, then the certificate of every part (kit/part_kernel.py), the differences between
the two, and the text.  The SHA-256 of every text is compared with data/sums.tsv.xz before it is written."""
import hashlib, io, json, lzma, math, os, re, runpy, sys, tempfile
from fractions import Fraction as Q
sys.set_int_max_str_digits(0); HERE = os.path.dirname(os.path.abspath(__file__)); KIT = HERE + '/kit'; sys.path.insert(0, KIT); DATA = os.environ.get('SIDES_DATA', HERE + '/../data')
U = 2. ** 64; FACS = (1.3, 1.7, 1.15, 2.2); CLS = {'mix1': 'Mix1', 'mx2': 'Mx2', 'mix3': 'Mix3'}; OK = ' := by decide +kernel'; DK = '(by decide +kernel)'; OPTIONS = 'set_option autoImplicit false\nset_option linter.all false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n'
lst = lambda L: '[' + ', '.join(map(str, L)) + ']'; par = lambda v: '(%d)' % v; boo = lambda v: 'true' if v else 'false'
KERNELS = {}


def chart(base):
    """the Lean module of a chart out of the name of its row file"""
    m = re.match(r'^rows_(mix1|mx2|mix3)_sx([vt])_([0-9m_]+)\.py$', base); return 'ChartSX%s%sE%sV1' % (CLS[m.group(1)], m.group(2).upper(), m.group(3).replace('_', 'p'))


def unpack(st, n): return [(-(f >> 1) if f & 1 else f >> 1) for f in ((st >> (96 * i)) & ((1 << 96) - 1) for i in range(n))]


def pack(cs): return sum((2 * abs(v) + (v < 0)) << (96 * n) for n, v in enumerate(cs))


def kernel(part, base, orders, form):
    """the kernel of a chart for the given orders, ready for the last digits of the kind `form`"""
    import digits, pk2fast_v3, part_kernel
    digits.FORM = form; k = (part, base, tuple(orders), form)
    if k not in KERNELS: KERNELS[k] = (part_kernel.PartKernel if part else pk2fast_v3.Kernel)(HERE + '/rows/' + base, *orders)
    return KERNELS[k]


def finished(p):
    """the finished tube: centres, monomials, radii, box, kit"""
    form, ed, base, c, h, x, orders = p; k = kernel(False, base, orders, form); cq, hq = [Q(a) for a in c], [Q(a) for a in h]; cf = [float(a) for a in cq]; hf = [float(a) for a in hq]
    if ed in (2, 3): hf = [float(b) + 2.0 ** -52 * (abs(float(a)) + float(b)) + 2.0 ** -62 for a, b in zip(cq, hq)]
    r = k.cell(cf, hf, [complex(u, v) for u, v in x], certout=True, facs=FACS, its=8)
    if r['rc']: raise RuntimeError('the finished tube did not close')
    C = r['cert']; n = len(k.ts6); box = []
    for b in range(3): d = {tuple(t): v for t, v in C['pcs'][b]}; box += [d[0, 0, 0], d[tuple(int(i == b) for i in range(3))]]
    return dict(cen=[tuple(unpack(int(c[0][q]), n) for q in (0, 1)) for c in C['cen_st']], ts=[tuple(t) for t in k.ts6], rad=[int(v) for v in C['radN']], box=box, kit=C['LR'], base=base)


def halves(b, path):
    """the part of the box b that a path names: s, c, x = the side that is halved, 0 or 1 = the lower or the upper half"""
    b = list(b)
    for a, g in re.findall('([scx])([01])', path): i = 2 * 'scx'.index(a); h = b[i + 1] // 2; b[i] += h if g == '1' else -h; b[i + 1] = h
    return b


def move(cs, ts, m, D):
    """a polynomial in the coordinates of a part, times 2^(D (e0 + e1 + e2)); the part is b = c + M g, h = g 2^e in every direction, m = its three pairs (M, e)"""
    P = dict(zip(ts, cs))
    for a in range(3):
        M, e = m[a]
        if e == 0: continue
        R = {}
        for t, v in P.items():
            for b in range(t[a] + 1): u = t[:a] + (b,) + t[a + 1:]; R[u] = R.get(u, 0) + v * 2 ** (e * (D - t[a])) * math.comb(t[a], b) * M ** (t[a] - b)
        P = R
    return P


def certificate(O, b, orders, form, refine, steps, off=None):
    """the certificate of the part b; Newton's method starts at the value that the finished tube has in the middle of the part"""
    q = [(b[2 * a] - O['box'][2 * a]) / O['box'][2 * a + 1] for a in range(3)]; x = [complex(*[sum(c * q[0] ** t[0] * q[1] ** t[1] * q[2] ** t[2] for t, c in zip(O['ts'], O['cen'][j][p])) / U for p in (0, 1)]) for j in range(6)]
    k = kernel(True, O['base'], orders, form); C = k.part(b, x, refine, steps, O, off)
    if C is None: raise RuntimeError('a part did not close')
    return C, [tuple(t) for t in k.ts6]


def compared(O, b, C, ts, cut):
    """what the side module says about the certificate C of the part b: its centres whole and cut to degree `cut`, with their radii, and the differences to the centres of the finished tube"""
    st = [tuple(int(v) for v in c[0]) for c in C['cen_st']]; dec = [tuple(unpack(v, len(ts)) for v in s) for s in st]; rin = [int(v) for v in C['rinN']]; m = []
    for a in range(3): g = b[2 * a + 1]; m.append(((b[2 * a] - O['box'][2 * a]) // g, (O['box'][2 * a + 1] // g).bit_length() - 1))
    D = max(max(t) for t in O['ts']); kk = D * sum(e for _, e in m); dls = []
    for p in (0, 1):
        for j in range(6): X = move(O['cen'][j][p], O['ts'], m, D); dls.append([X.get(t, 0) - (v << kk) for t, v in zip(ts, dec[j][p])])
    keep = [i for i, t in enumerate(ts) if sum(t) <= cut]; rn = list(rin)
    for j in range(6):
        for p in (0, 1): rn[j + 6 * p] += sum(abs(v) for t, v in zip(ts, dec[j][p]) if sum(t) > cut)
    return dict(ts=ts, st=st, rin=rin, ts6=[ts[i] for i in keep], st6=[tuple(pack([dec[j][p][i] for i in keep]) for p in (0, 1)) for j in range(6)], rn=rn, m=m, D=D, dls=dls)


def literals(L):
    """a list of whole numbers in the form that Lean reads fastest"""
    return '[' + ', '.join('(Int.ofNat (nat_lit %d))' % v if v >= 0 else '(Int.negSucc (nat_lit %d))' % (-v - 1) for v in L) + ']'


def before(ts):
    """for every monomial from the fifth on: the place of a monomial of one degree less, and the coordinate that is multiplied"""
    ix = {t: i for i, t in enumerate(ts)}; o = []
    for t in ts[4:]: a = 0 if t[0] else 1 if t[1] else 2; o.append((ix[t[:a] + (t[a] - 1,) + t[a + 1:]], 1 + a))
    return o


def data(nm, b, ts, st, rin): return 'def %s : TD := { c0 := (%d), g0 := (%d), c1 := (%d), g1 := (%d), c2 := (%d), g2 := (%d), wd := 96, ts := %s, cen := [%s], rin := %s }' % ((nm,) + tuple(b) + (lst(ts), ', '.join('[(%d, %d)]' % s for s in st), lst(rin)))


def certificate_text(pkg, tb, path, name, ch, C, orders, by):
    """the module of one certificate, as (imports, text)"""
    import emit_lean_v4 as E4
    MEM = {}; E4.write_new = lambda p, t, *a, **k: MEM.__setitem__(str(p), t); av, so = sys.argv, sys.stdout
    with tempfile.TemporaryDirectory() as tmpd:
        tmp = os.path.join(tmpd, name + '.cert.json')   # this name stands in the comment
        with open(tmp, 'w') as o: json.dump(C, o, default=int)
        sys.argv, sys.stdout = ['emit', tmp, ch, name, '/MEM'], io.StringIO()
        try: runpy.run_path(KIT + '/emit_lean1_v2dc.py', run_name='__main__')
        except SystemExit as e:
            if e.code not in (None, 0): raise RuntimeError('the text was not written: %s' % e.code)
        finally: sys.argv, sys.stdout = av, so
    imp, body = [], ['/-! # %s.MC.%s_%s: sharp certificate %s on the part `%s` of the box of the tube %s, chart PK2.%s (%s) -/' % (pkg, tb, path or 'r', tuple(orders), path or 'r', tb, ch, by)]
    for s in ('', 'K', 'R', 'T'):
        body.append('-- ==== %s%s ====' % (name, s))
        for l in MEM['/MEM/%s%s.lean' % (name, s)].splitlines():
            g = re.match(r'^import\s+(\S+)\s*$', l)
            if g:
                if not g.group(1).startswith('PK2.' + name) and g.group(1) not in imp: imp.append(g.group(1))
            elif not re.match(r'^set_option\s+(autoImplicit|maxRecDepth|maxHeartbeats)\b', l): body.append(l)
    return imp, '\n'.join(body) + '\n'


def text(row, W):
    """the Lean text of one line of the table; W = the words of its edition"""
    pkg, _, tb = row['m'].split('.'); O = finished(row['p']); ch = chart(O['base']); bi = O['box']
    if 'c' in row:   # a module with one certificate alone
        path, orders = row['c']; tb = tb[:tb.rindex('_')]; C, _ = certificate(O, halves(bi, path), orders, *row['k']); i, t = certificate_text(pkg, tb, path, '%s%s_%s' % (W['prefix'], tb, path or 'r'), ch, C, orders, W['head'])
        return ''.join('import %s\n' % v for v in i) + OPTIONS + t
    sides = row['t']   # sides: {side: [closed for every end mass, [[path, orders, kit of the leaves, a leaf needs a large end mass, tree], ..]]}
    key = ch[ch.index('E', 7):].replace('V1', ''); own = {'Mix1': 'mix1', 'Mx2V': 'mix2', 'Mx2T': 'mix2', 'Mix3': 'mix3'}[ch[7:11]]; ex = [int(v.replace('m', '-')) for v in key[1:].split('p')]; xb = boo(bi[4] - bi[5] < 0); used = {}
    for sd in sides:
        for path, orders, *_ in sides[sd][1]: used.setdefault(path, orders)
    ix = {p: i for i, p in enumerate(used)}; Z, imp, T = {}, [], []; pre = lambda p: '%s%s_%s' % (W['prefix'], tb, p or 'r')
    for p in used:
        C, ts = certificate(O, halves(bi, p), used[p], *row['k'], row.get('w', {}).get(p)); Z[p] = compared(O, halves(bi, p), C, ts, W['cut'])
        if not W['whole']: imp.append('%s.MC.%s_%s' % (W['mc'], tb, p or 'r')); continue
        i, t = certificate_text(pkg, tb, p, pre(p), ch, C, used[p], W['head']); imp += [v for v in i if v not in imp]; T.append('section MCpart%d\n%s\nend MCpart%d\n' % (ix[p], t, ix[p]))
    more = W['lib'] + ['EKSL.Ev.' + row['v'], 'EKSL.CE.' + ch, 'MixTMKitsW192V1'] + ['E1L2.SeamS.KitWV1'] * any(t[2] != 'K6' for sd in sides for t in sides[sd][1]); imp += [v for v in more if v not in imp]
    head = ''.join('import %s\n' % v for v in imp) + '\n' + OPTIONS + '\n'
    if W['whole']: head += '/-! merged by e1Lead2 merge_mods_v1.py: %s, then the side module -/\n\n' % ', '.join('%s.MC.%s_%s' % (pkg, tb, p or 'r') for p in used) + '\n'.join(T) + '\n\n\n'
    TDN = 'EKSL.Ev.%s.%s.td' % (row['v'], tb); z6 = lst([0] * 6); closed = lambda sd: 'for every end mass' if sides[sd][0] else 'from the end mass 10^4 on'; leaf = '%s %%s T_%%d %%s %s.%%s %%s PBs e %%s %%s' % (W['leaf'], W['flag'])
    L = ['/-! # %s.MS.%s (%s): the tube `%s` of the slice seam (chart PK2.%s, own class .%s, official data %s), %d parts with their own certificates (partJoin1\'s PJN.SideV1), closed sides: %s. Standard axioms only. -/' % (pkg, tb, W['by'], tb, ch, own, TDN, len(used), ', '.join('%s %s' % (sd, closed(sd)) for sd in sides)), '',
         'namespace %s.MS.%s' % (pkg, tb), '', W['open'], '',
         'noncomputable def C : C1SX.Seam.XChart .%s := ⟨%s, %s, %s, %s, _, _, _, _, PK2.%s.body, PK2.%s.outB, EKSL.CE.%s.rowsEq⟩' % (own, lst([max(v, 0) for v in ex]), lst([max(-v, 0) for v in ex]), z6, z6, ch, ch, ch),
         'noncomputable abbrev D : EKSL.L.TubeD := %s' % TDN, 'def e : List ℕ := ' + lst(row['g']), 'theorem hE : pbOK false PBs e C.EXp C.EXn C.E2p C.E2n = true' + OK] + ['theorem rf%s : %s .%s %s PBs e = true%s' % (sd, W['rf'], own, boo(sd == 'B'), OK) for sd in sides]
    lists = {'pr8': {}, 'pr': {}}
    for p in used:
        z, i, name = Z[p], ix[p], 'PK2.' + pre(p); KN = 'K%d' % used[p][2]; KP = 'K%d' % max(O['kit'], used[p][2]); mm = '(%s)' % ', '.join('((%d), %d)' % v for v in z['m']); b = halves(bi, p); bs = ' '.join(map(par, b))
        L += ['', '/-! ## part %d: `%s` -/' % (i, p or 'r'), data('T8_%d' % i, b, z['ts'], z['st'], z['rin']), data('T_%d' % i, b, z['ts6'], z['st6'], z['rn'])]
        for nm, ts in (('pr8', z['ts']), ('pr', z['ts6'])):
            if tuple(ts) not in lists[nm]: lists[nm][tuple(ts)] = '%s_%d' % (nm, i); L.append('def %s_%d : List (ℕ × ℕ) := %s' % (nm, i, lst(before(ts))))
        a8, a6 = lists['pr8'][tuple(z['ts'])], lists['pr'][tuple(z['ts6'])]
        L += ['def dls_%d : List (List ℤ) := [%s]' % (i, ', '.join(map(literals if row.get('d') else lst, z['dls']))), 'theorem td8_%d : tdOK %s T8_%d %s = true%s' % (i, KN, i, a8, OK), 'theorem td_%d : tdOK %s T_%d %s = true%s' % (i, KN, i, a6, OK), 'theorem tr_%d : JSL2h3bSX.truncOK T8_%d T_%d %d = true%s' % (i, i, i, W['cut'], OK),
              'theorem data_%d : C1XL.Ext.dataB 6 %s.parSt D.body D.body = true%s' % (i, name, OK), 'theorem box_%d : C1XL.Ext.boxB %s D.c0 D.h0 D.c1 D.h1 D.c2 D.h2 %s = true%s' % (i, mm, bs, OK),
              'theorem cut_%d : C1XL.Ext.cutB %s D.K %s %s %d D.wd D.ts6 D.cenSt D.radN 6 %s.wd %s.ts6 %s.cenSt %s.rinN dls_%d = true%s' % (i, KP, KN, mm, z['D'], name, name, name, name, i, OK),
              'theorem pass_%d : PJN.Pass D.K D.wd D.ts6 D.tsY D.c0 D.h0 D.c1 D.h1 D.c2 D.h2 D.cenSt D.radN D.body D.outB %s %s.wd %s.ts6 %s.tsY %s %s.cenSt %s.rinN :=' % (i, KN, name, name, name, bs, name, name),
              '  PJN.pass_of D.hK D.hS D.hh0 D.hh1 D.hh2 D.htube %s_lok rfl (pcs := %s.pcs) (parSt := %s.parSt) (lamSt := []) (radN := %s.radN) rfl (fun q => by obtain ⟨y, h1, h2, -⟩ := %s.tube q; exact ⟨y, h1, h2⟩) %s.loc data_%d box_%d %s_lok cut_%d' % (KN, name, name, name, name, name, i, i, KP, i)]
        for sd in sides:
            for path, _, kit, large, tree in sides[sd][1]:
                if path != p: continue
                every = sides[sd][0]; sb = boo(sd == 'B'); f = leaf % (kit, i, a6, own, sb, boo(large), xb); lv = []; tok = iter(tree.split())
                def walk(bx):
                    w = next(tok)
                    if w[0] != 'n': lv.append((w, bx)); return '(.lf %s)' % w, '(lf_ok %s L%s%d_%d)' % (DK, sd, i, len(lv) - 1)
                    (a, pa), (c, pc) = walk('(half %s %s false)' % (bx, w[1])), walk('(half %s %s true)' % (bx, w[1])); return '(.nd %s %s %s)' % (w[1], a, c), '(nd_ok %s %s %s)' % (DK, pa, pc)
                t_, p_ = walk('rootB'); T0 = 'T0' if every else '(10 ^ 4)'
                L += ['def tree%s_%d : Ct := %s' % (sd, i, t_)] + ['theorem L%s%d_%d : %s %s %s = true%s' % (sd, i, n, f, a, c, OK) for n, (a, c) in enumerate(lv)] + ['theorem tree%s_%d_ok : chkT (%s) tree%s_%d rootB = true := %s' % (sd, i, f, sd, i, p_)]
                L += ['theorem d%s_%d %s: SdD %s .%s C %s %s D %s :=' % (sd, i, '(T0 : ℝ) (hT : 0 ≤ T0) ' if every else '', T0, own, xb, sb, bs),
                      '  %s C %s %s D rfl rfl %s_lok rfl %s %s %s pass_%d %s hE rf%s %s_lok rfl td_%d ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ _ _ y hin _ => JSL2h3bSX.hyc_trunc %s_lok rfl td8_%d td_%d tr_%d _ y (PJN.hyc_self rfl hin)) tree%s_%d_ok %s %s (%s)' % (W['part'], xb, sb, KN, DK, DK, DK, i, DK, sd, kit, i, KN, i, i, i, sd, i, 'T0' if every else '_', 'hT' if every else '(by norm_num)', 'fun _ => rfl' if large else 'fun h => absurd h (by decide)')]
    P = []
    for sd in sides:
        every, mine = sides[sd][0], [t[0] for t in sides[sd][1]]; T0 = 'T0' if every else '(10 ^ 4)'; sb = boo(sd == 'B'); ar = '(T0 : ℝ) (hT : 0 ≤ T0) ' if every else ''
        def join(p, top=True):
            if p in mine: return 'd%s_%d%s' % (sd, ix[p], ' T0 hT' if every else '')
            a = next(q for q in mine if q.startswith(p))[len(p)]; t = 'PJN.sd_half_%s %s %s %s (%s) (%s)' % ('uCt'['scx'.index(a)], DK, DK, DK, join(p + a + '0', False), join(p + a + '1', False))
            return t if top or not W['show'] else 'show SdD %s .%s C %s %s D %s from %s' % (T0, own, xb, sb, ' '.join(map(par, halves(bi, p))), t)
        L += ['', '/-- **side %s of the tube is closed %s** (%d parts) -/' % (sd, 'for every end mass' if every else 'from `10^4` on', len(mine)), 'theorem j%s %s: SdD %s .%s C %s %s D %s := %s' % (sd, ar, T0, own, xb, sb, ' '.join(map(par, bi)), join('')),
              'theorem side%s %s: RLF1.LeafCloseDXrG %s (%s .%s C %s D) (R0SE.NonOwn.clsIdx (C1PD.canCls .%s)) := %s (j%s%s)' % (sd, ar, T0, 'zdXP' if xb == 'true' else 'zdX', own, sb, own, 'side_XP' if xb == 'true' else 'side_X', sd, ' T0 hT' if every else '')]
        P.append('#print axioms %s.MS.%s.side%s' % (pkg, tb, sd))
    t = head + '\n'.join(L + ['', 'end %s.MS.%s' % (pkg, tb), ''] + P) + '\n'
    return t.replace('PK2.' + W['prefix'] + tb, 'PK2.' + W['name'] + tb) if 'name' in W else t   # certificates that were renamed later keep their first name in the comments


def kind(row):
    """the kind of last digits, the refinement and the number of steps that give the first certificate of a text back (used once, when the table was made)"""
    O = finished(row['p']); path, orders = row['c'] if 'c' in row else next(iter(row['t'].values()))[1][0][:2]; b = halves(O['box'], path)
    for refine, steps in ((1, 2), (1, 8), (1, 0), (0, 2), (0, 8)):
        for form in 'badc':
            try: C, _ = certificate(O, b, orders, form, refine, steps)
            except RuntimeError: continue
            y = '[' + ', '.join('[' + ', '.join('[(%d, %d)]' % tuple(int(v) for v in e[0]) for e in r) + ']' for r in C['Y_st']) + ']'
            if all(q in (None, hashlib.md5(v.encode()).hexdigest()[:6]) for q, v in zip(row['q'], (y, lst(C['rinN'])))): return [form, refine, steps]
    return None


def rows(want):
    """the lines of the table for the modules in want, or all lines if want is None"""
    with lzma.open(DATA + '/sides.jsonl.xz', 'rt') as f:
        for l in f:
            if want is None or l[6:l.index('"', 6)] in want: yield json.loads(l)


def write(row, W, outd, want):
    t = text(row, W[row['e']]).encode()
    if hashlib.sha256(t).hexdigest() != want[row['m']]: print('the text of %s came out with another sum and was not written' % row['m'], file=sys.stderr); return 1
    fn = os.path.join(outd, row['m'].replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(fn), exist_ok=True); tmp = '%s/.%s.part%d' % (os.path.dirname(fn), os.path.basename(fn), os.getpid())
    with open(tmp, 'wb') as o: o.write(t)
    os.replace(tmp, fn); return 0


def tables():
    with lzma.open(DATA + '/sums.tsv.xz', 'rt') as f: return json.load(open(DATA + '/editions.json')), dict(l.split() for l in f)


def many(names, outd, lanes):
    """many modules at once: LANES processes, every one gets its lines of the table by its standard input"""
    import subprocess, threading
    want = None if names == 'all' else set(open(names).read().split()); R = list(rows(want)); lost = (want or set()) - {r['m'] for r in R}
    if lost: sys.exit('no such module: ' + ' '.join(sorted(lost)[:5]))
    R.sort(key=lambda r: (-sum(len(v[1]) for v in r.get('t', {}).values()), r['m'])); n = max(1, min(lanes, len(R))); one = {v: '1' for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS')}
    P = [subprocess.Popen([sys.executable, '-B', os.path.abspath(__file__), '--lines', outd], stdin=subprocess.PIPE, text=True, env={**os.environ, **one}) for _ in range(n)]
    def deal(i): P[i].stdin.write(''.join(json.dumps(r) + '\n' for r in R[i::n])); P[i].stdin.close()
    T = [threading.Thread(target=deal, args=(i,)) for i in range(n)]; [t.start() for t in T]; [t.join() for t in T]
    bad = sum(p.wait() != 0 for p in P); print(len(R), 'modules,', n, 'processes,', bad, 'ended with a fault'); sys.exit(3 if bad else 0)


if __name__ == '__main__':
    if sys.argv[1] == '--many': many(sys.argv[2], sys.argv[3], int(sys.argv[4]))
    W, want = tables()
    if sys.argv[1] == '--lines': sys.exit(3 * (sum([write(json.loads(l), W, sys.argv[2], want) for l in sys.stdin]) > 0))
    row = next(rows({sys.argv[1]}), None)
    if row is None: sys.exit('no such module: ' + sys.argv[1])
    os.environ.update({v: '1' for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS')}); sys.exit(3 * write(row, W, sys.argv[2], want))
