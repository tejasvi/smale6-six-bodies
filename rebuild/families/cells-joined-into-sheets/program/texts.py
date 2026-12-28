"""texts.py NAME|@FILE|ALL|LIST OUT [PROCESSES]: writes the files of the package EJ1GJ; OUT = -: only says which texts of other folders these files need.
F files: cells with their numbers;  C files: contacts;  G files: the list of the cells of a sheet;  S files: one slab of a sheet;  the 81 others lie in data/texts.tar.xz.
Only the F files read other files below OUT: the texts that they import (PEGC.L.., ENDCOV1E..)."""
import hashlib
import lzma
import multiprocessing
import os
import re
import sys
import tarfile
from array import array
from bisect import bisect_left
from collections import defaultdict
from fractions import Fraction as Fr
from itertools import accumulate

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import regions as R                                                            # noqa: E402
import sources                                                                 # noqa: E402

DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
PLAIN = '0', '0', '0'                                                          # most contacts: neither cell is turned, the point with the first setting
SETTING = [(Fr(1, 4),) * 3, (Fr(2, 5),) * 3, (Fr(1, 16), Fr(1, 4), Fr(1, 4)), (Fr(1, 4), Fr(1, 16), Fr(1, 16))]
KIND = {'PEGC.FormY.FY': (0, 'kd_y'), 'C13ESC.LQZ.Fq': (0, 'kd_q'), 'EJ1ESC.FormP.Fp': (1, 'kd_p'), 'PEGC.Far.FM': (2, 'kd_M'), 'EJ1GC.Map.FL': (3, 'kd_L')}
OPEN = 'open EJ1GC.RG EJ1GC.CW EJ1GC.CN EJ1GC.SL EJ1GC.TB'
HEAD = {'0': ('EJ1GC.CelCV1', True, OPEN + ' EJ1GC.CF EJ1GC.CB EJ1ESC.Contact'), '1': ('EJ1GC.CelLV1', False, OPEN + ' EJ1ESC.Contact'),
        '2': ('EJ1GC.CelFV1', False, OPEN + ' EJ1GC.CF EJ1ESC.Contact'), '3': ('EJ1GC.CelNV2', False, OPEN + ' EJ1ESC.Contact')}
WHAT = '(endJunc1, %s.py; INPUT 33b, region A1, GROUP C round S(0;2,3), JOIN): %s.  Standard axioms only. -/'
nums = lambda l: ', '.join(map(str, l))
four = lambda w: '⟨%d, %d, %d, %d⟩' % tuple(w)
region = lambda r: '⟨%d, ⟨%s⟩⟩' % (r[0], nums(r[1]))
stem = lambda n: re.sub(r'\d+$', '', n)[:-1]                                    # generation of an F or C file: '', 'Nb', 'Nc', .. 'X0'
late = lambda g: 'x' + g[1:]                                                   # cells that a later generation takes up again have this behind their number


def columns(name):
    """data/<name>.xz: one column a line, name TAB numbers; a + before the name: differences"""
    r = {}
    with lzma.open(os.path.join(DATA, name + '.xz'), 'rt', encoding='utf-8') as f:
        for l in f:
            k, v = l.rstrip('\n').split('\t', 1)
            r[k.lstrip('+')] = v.split() if k[0] == '=' else list(accumulate(map(int, v.split()))) if k[0] == '+' else list(map(int, v.split()))
    return {k.lstrip('='): v for k, v in r.items()}


class Zone:
    def __init__(s, z):
        """the cells, contacts, sheets and slabs of one zone"""
        s.z = z
        c = columns(z)
        s.region, s.name, s.file, s.home = {}, {}, {}, {}
        box = list(zip(*(c['box%d' % i] for i in range(6))))
        box = [(b[0], b[0] + b[1], b[2], b[2] + b[3], b[4], b[4] + b[5]) for b in box]
        mods, k, i, m0, n = c['modules'], -1, 0, None, 0
        form = [l.rstrip('\n') for l in open(os.path.join(DATA, 'sentences.txt'), encoding='utf-8')]
        for f in c['files']:
            f, m, tag, head, *said = f.split(',')
            l = []
            for j in range(n, n + int(m)):
                k += 1 + c['cell'][j]
                m1 = mods[c['module'][j]]
                i = c['index'][j] if m1 != m0 else i + 1 + c['index'][j]
                m0 = m1
                a = str(k) + (late(stem(f)) if c['late'][j] else '')
                s.name[a] = (k, m1, i, form[c['sentence'][j]])
                s.region[k] = (c['code'][j], box[j])
                l.append(a)
                s.home[a] = f
            s.file[f] = (l, tag, head, int(said[0]) if said else len(l))
            n += int(m)
        for j, k in enumerate(c['other']):                                     # cells of files that no one needs; contacts with them give points
            s.region[k] = (c['othercode'][j], tuple(c['otherbox'][6 * j:6 * j + 6]))
        s.more = defaultdict(list)                                             # imports that no cell of the file needs any more
        for v in c['more']:
            f, m = v.split(',')
            s.more[f].append(m)
        s.special = {}
        for v in c['special']:
            a, b, *v = v.split(',')
            s.special[(int(a), int(b))] = v
        s.contact, s.place, s.said, by, n = {}, {}, {}, defaultdict(set), 0
        for f in c['contactfiles']:
            f, m, *said = f.split(',')
            s.said[f] = int(said[0]) if said else int(m)
            l = [(a, a + d) for a, d in zip(c['first'][n:n + int(m)], c['second'][n:n + int(m)])]
            s.contact[f] = l
            for p in l:
                s.place[p] = f
            by[stem(f)].update((min(p), max(p)) for p in l)
            n += int(m)
        n = 0
        for g in c['otherfiles']:
            g, m = g.split(',')
            by[g if g != '-' else ''].update((a, a + d) for a, d in zip(c['otherfirst'][n:n + int(m)], c['othersecond'][n:n + int(m)]))
            n += int(m)
        for v in c['via']:
            a, b, f = v.split(',')
            s.place[(int(a), int(b))] = f
        s.touch = defaultdict(list)                                            # the contacts of a cell in one generation, in order
        for g in by:
            for p in sorted(by[g]):
                s.touch[(g, p[0])].append(p)
                s.touch[(g, p[1])].append(p)
        s.extra = defaultdict(dict)                                            # points of contacts that no file holds any more: cell, place in its list, the point in the coordinates of its box
        for v in c['extra']:
            a, m, *v = v.split(',')
            s.extra[a][int(m)] = tuple(map(int, v))
        s.sheet, s.slab, n = {}, {}, 0
        for v in c['sheets']:
            g, old, m = v.split(',')
            s.sheet[g] = (old, c['member'][n:n + int(m)])
            n += int(m)
        n = 0
        for v in c['slabs']:
            f, g, xa, xb, m = v.split(',')
            s.slab[f] = (g, int(xa), int(xb), c['taken'][n:n + int(m)])
            n += int(m)
        s.lists, s.pts = {}, {}

    def head(s, f, imports, program, what, opens, opts):
        q = 'EJ1GJ.%s' % s.z
        return ['import ' + i for i in imports] + ['set_option ' + o for o in opts] + ['/-! %s.%s ' % (q, f) + WHAT % (program, what), 'namespace ' + q, opens]

    def point(s, p):
        """the common point of the two cells of the contact p"""
        v = s.special.get(p, PLAIN)
        if v[2] == 'at':
            return tuple(map(int, v[3:7])), Fr(int(v[7]), int(v[8]))
        return R.point(*s.region[p[0]], *s.region[p[1]], *SETTING[int(v[2])])

    def points(s, a):
        """the different points of the cell named a, in order: (w, e), or its place in the box if it is given so; and for each contact the number of its point"""
        if a not in s.pts:
            if len(s.pts) > 4000:
                s.pts.clear()
            k = s.name[a][0]
            f = s.region[k][0]
            l, no, of = [], {}, {}
            for p in s.touch[(stem(s.home[a]), k)]:
                w, e = s.point(p)
                t, x, q, v = w
                u = (Fr(t, v), Fr(x, v), Fr(v, q)) if f == 0 else (Fr(t, v), Fr(x, v), e) if f in (3, 4) else (Fr(t, q), Fr(x, v), Fr(q, v))
                if u not in no:
                    while len(l) in s.extra.get(a, ()):
                        l.append(s.extra[a][len(l)])
                    no[u] = len(l)
                    l.append((w, e))
                of[p] = no[u]
            while len(l) in s.extra.get(a, ()):
                l.append(s.extra[a][len(l)])
            s.pts[a] = l, of
        return s.pts[a]

    def F(s, f, src):
        cells, tag, head, said = s.file[f]
        lib, fresh, opens = HEAD[head]
        imp, L = set(s.more[f]), []
        for a in cells:
            k, mod, i, form = s.name[a]
            imp.update([mod] if mod.startswith('ENDCOV1E') else [mod, mod.replace('PEGC.L', 'PEGC.T'), mod.replace('PEGC.L', 'PEGC.Z')])
            c, h, C, rad, rin, d = src.cell(mod, i)
            code, box = s.region[k]
            rows = []
            for u in s.points(a)[0]:
                u = u if len(u) == 4 else R.in_box(code, c, h, *u)
                rows.append('(%s, [%s])' % (four(u), nums(sources.values(C, d, u))))
            L.append('def D%s : CD := ⟨%d, ⟨%s⟩, (%s), (%s), [%s], [%s], [%s]⟩' % (a, code, nums(box), nums(c), nums(h), nums(rad), nums(rin), ', '.join(rows)))
            if '{g}' in form:
                form = form.replace('{g}', four(GAMMA[(c[1], h[1])]))
            L.append(form.replace('{k}', a).replace('{m}', mod if mod.startswith('ENDCOV1E') else mod[6:]).replace('{i}', str(i)))
        o = ['autoImplicit false'] + ['Elab.async false'] * fresh + ['maxHeartbeats 4000000', 'maxRecDepth 1000000']
        return s.head(f, [lib] + sorted(imp), 'emitF', '%d one-zero cells of zone %s with their numbers' % (said, tag), opens, o) + L

    def C(s, f):
        g, L, imp, turned = stem(f), [], set(), False
        key = lambda n: str(int(n[1:])) if re.match(r'F\d+$', n) else n
        for a, b in s.contact[f]:
            p = (min(a, b), max(a, b))
            na, nb = (str(k) + late(g) if str(k) + late(g) in s.name else str(k) for k in (a, b))
            i, j = s.points(na)[1][p], s.points(nb)[1][p]
            w, e = s.point(p)
            ta, tb = s.special.get(p, PLAIN)[:2]
            (ka, xa), (kb, xb) = (KIND[s.name[n][3].split()[4]] for n in (na, nb))
            side = '(Or.%s ⟨rfl, rfl⟩)'
            if ka >= 2 > kb:
                fn, end = 'EJ1GC.RO.comR' if ta == '1' else 'comF', side % ('inl' if ka == 2 else 'inr')
            elif tb == '1':
                fn, end = 'EJ1GC.RO.comQ', side % ('inl' if kb == 2 else 'inr')
            else:
                fn, end = 'comD', '(by decide) ' + ('(fun _ => Or.inr rfl)' if xa == xb else '(fun _ => Or.inl rfl)' if ka == kb else '(fun h => absurd h (by decide))')
            turned |= ta != tb
            L.append("theorem C%d_%d : ∃ w, ComW w K%d.%s.Z K%d.%s.Z := ⟨_, %s (i := %d) (i' := %d) (w := %s) (e := %s) K%s K%s %s %s %s (by decide +kernel)⟩"
                     % (a, b, a, 'itT' if ta == '1' else 'it', b, 'itT' if tb == '1' else 'it', fn, i, j, four(w), str(e).replace('/', ' / '), na, nb, xa, xb, end))
            imp |= {s.home[n] for n in (na, nb, str(a), str(b))}
        lib = ['EJ1GC.CelCV1', 'EJ1GC.RotV3' if turned else 'EJ1GC.ConFV1'] + ['EJ1GJ.%s.%s' % (s.z, n) for n in sorted(imp, key=(lambda n: (n[0] == 'F', n)) if g[:1] == 'X' else key if g else None)]
        return s.head(f, lib, 'emitF', '%d contacts' % s.said[f], HEAD['0'][2], ['autoImplicit false', 'Elab.async false', 'maxHeartbeats 4000000', 'maxRecDepth 1000000']) + L

    # ---- sheets ----
    def cells(s, g):
        """the cells of the sheet g in the order of its list, the lengths of the lists out of which it grew, the least and the largest x of each cell"""
        if g not in s.lists:
            old, m = s.sheet[g]
            l, n = s.cells(old)[:2] if old != '-' else ([], [])
            new = R.order(m, s.region)
            l = l + new
            s.lists[g] = l, n + [len(new)], array('q', [s.region[k][1][2] for k in l]), array('q', [s.region[k][1][3] for k in l])
        return s.lists[g]

    OPTS = ['autoImplicit false', 'linter.all false', 'Elab.async false', 'maxHeartbeats 0', 'maxRecDepth 1000000']

    def lib(s):
        return ('EJ1GC.RotV1', ' EJ1GC.RO') if s.z == 'U2' else ('EJ1GC.SlabQV1', '')

    def G(s, f):
        g = f[1:]
        old, _ = s.sheet[g]
        l, parts, x0, x1 = s.cells(g)
        n, m = len(l), parts[-1]
        l = l[n - m:]
        nc, tab = 'noncomputable def ', ' : ELT1UN.LT Rg := '
        items = lambda q: tree(['K%d.it' % k for k in q])
        plain = lambda q: tree([region(s.region[k]) for k in q])
        A, B, E = ('G', 'gp', 'ge') if old == '-' else ('H', 'hp', 'he')
        c = range(0, m, 512)
        big = lambda name, sep='.nd %d ': over(['%s%s_%d' % (name, g, j) for j in range(len(c))], lambda q, a, b: '(' + (sep % (512 * q) if '%' in sep else sep) + a + ' ' + b + ')')
        L = []
        if old == '-' or m > 512:
            for j, a in enumerate(c):
                L += [nc + '%s%s_%d : ELT1UN.LT It := ' % (A, g, j) + items(l[a:a + 512]), nc + '%s%s_%d' % (B, g, j) + tab + plain(l[a:a + 512]), 'theorem %s%s_%d : mapG %s%s_%d = %s%s_%d := sam_ok _ _ (by decide +kernel)' % (E, g, j, A, g, j, B, g, j)]
            t = [nc + '%s%s : ELT1UN.LT It := ' % (A, g) + big(A), nc + '%s%s' % (B, g) + tab + big(B), 'theorem %s%s : mapG %s%s = %s%s := ' % (E, g, A, g, B, g) + big(E, 'nd_eq ')]
        else:
            t = [nc + '%s%s : ELT1UN.LT It := ' % (A, g) + items(l), nc + '%s%s' % (B, g) + tab + plain(l), 'theorem %s%s : mapG %s%s = %s%s := sam_ok _ _ (by decide +kernel)' % (E, g, A, g, B, g)]
        if old == '-':
            L += ['/-- the cells of sheet %s -/' % g[-1], t[0], '/-- their regions as a plain table -/', t[1], t[2]]
        else:
            L += t + ['/-- the %d cells of sheet %s and %d late ones -/' % (n - m, old, m), nc + 'G%s : ELT1UN.LT It := (.nd %d G%s H%s)' % (g, n - m, old, g), '/-- their regions as a plain table -/', nc + 'gp%s' % g + tab + '(.nd %d gp%s hp%s)' % (n - m, old, g),
                      'theorem ge%s : mapG G%s = gp%s := nd_eq ge%s he%s' % (g, g, g, old, g), 'theorem hn%s : (Nat.beq %d hp%s.size && hp%s.wf) = true := by decide +kernel' % (g, m, g, g)]
        L += ['theorem o%s : gp%s.allI (fun _ g => okR g) 0 = true := by decide +kernel' % (g, g), 'theorem n%s : (Nat.beq %d gp%s.size && gp%s.wf) = true := by decide +kernel' % (g, n, g, g),
              'theorem x%s : gp%s.allI (fun _ g => Nat.ble %d g.b.x0 && Nat.ble g.b.x1 %d) 0 = true := by decide +kernel' % (g, g, min(x0), max(x1))]
        key = lambda n: str(int(n[1:])) if re.match(r'F\d+$', n) else n
        lib, ro = s.lib()
        what = 'the %d cells of sheet %s' % (n, g[-1]) if old == '-' else '%d late cells for sheet %s' % (m, old)
        imp = [lib] + ['EJ1GJ.%s.G%s' % (s.z, old)] * (old != '-') + ['EJ1GJ.%s.%s' % (s.z, x) for x in sorted({s.home[str(k)] for k in l}, key=key if old == '-' else None)]
        return s.head(f, imp, 'emitS' if old == '-' else 'emitA', what, 'open EJ1GC.RG EJ1GC.CN EJ1GC.SL EJ1GC.TX' + ro, s.OPTS) + L

    def S(s, f):
        g, xa, xb, taken = s.slab[f]
        cells, parts, x0, x1 = s.cells(g)
        N, t, u = len(cells), f[1:], g[-1]
        at = [i for i, (a, b) in enumerate(zip(x0, x1)) if b >= xa and a <= xb]
        reg = [(c, (b[0], b[1], max(b[2], xa), min(b[3], xb), b[4], b[5])) for c, b in (s.region[cells[i]] for i in at)]
        ct, dr, nb, left = R.slab(reg, taken)
        assert not left, '%d pairs of the slab %s are left open' % (left, f)
        n, nc, nd = len(at), len(ct), len(dr)
        imp, pf = set(), []
        for i, j, w in ct:
            a, b = cells[at[i]], cells[at[j]]
            o = (a, b) in s.place
            c = (a, b) if o else (b, a)
            imp.add(s.place[c])
            pf.append('(all_lf (agr%d C%d_%d rfl rfl))' % ((1 if o else 2,) + c))
        H = [R.hull(*r) for r in reg]

        def hulls(cut, a, b, i, j):
            """the tree of the sheet over the places a .. b-1, only what lies in the slab: leaves i .. j-1"""
            if j - i == 1:
                return H[i], '(.lf ⟨%s⟩)' % nums(H[i])
            m, l, r = cut(a, b)
            k = bisect_left(at, m, i, j)
            if k == i:
                return hulls(r, m, b, i, j)
            if k == j:
                return hulls(l, a, m, i, j)
            (x, tx), (y, ty) = hulls(l, a, m, i, k), hulls(r, m, b, k, j)
            h = tuple((min, max)[q % 2](v) for q, v in enumerate(zip(x, y)))
            return h, '(.nd %d ⟨%s⟩ %s %s)' % (k - i, nums(h), tx, ty)
        d = 'noncomputable def '
        L = [d + 'ix%s : ELT1UN.LT ℕ := ' % t + tree(list(map(str, at))), d + 'gl%s : ELT1UN.LT Rg := ' % t + tree(list(map(region, reg))), d + 'hw%s : HW := ' % t + hulls(R.grown(parts) if len(parts) > 1 else R.halves, 0, N, 0, n)[1],
             d + 'ct%s : ELT1UN.LT (ℕ × ℕ) := ' % t + tree(['(%d, %d)' % (i, j) for i, j, w in ct]), d + 'wc%s : ELT1UN.LT Wt := ' % t + tree([four(w) for i, j, w in ct])]

        def pieces(items, name, ty, sz):
            """a long list in pieces of sz entries"""
            if len(items) <= sz:
                return [d + '%s : %s := ' % (name, ty) + tree(items)], 0
            c = -(-len(items) // sz)
            return [d + '%sp%d : %s := ' % (name, i, ty) + tree(items[i * sz:(i + 1) * sz]) for i in range(c)] + [d + '%s : %s := ' % (name, ty) + over(['%sp%d' % (name, i) for i in range(c)], lambda m, a, b: '(.nd %d %s %s)' % (m * sz, a, b))], c

        def each(name, th, c, sz, fun):
            """the test on every entry, piece by piece"""
            if not c:
                return ['theorem %s : (%s).allI (%s) 0 = true := by decide +kernel' % (th, name, fun)], th
            return ['theorem %sp%d : (%sp%d).allI (%s) %d = true := by decide +kernel' % (th, i, name, i, fun, i * sz) for i in range(c)], over(['%sp%d' % (th, i) for i in range(c)], lambda m, a, b: '(allI_nd %s %s)' % (a, b))
        l1, c1 = pieces(['⟨%d, %d, %d, %d, %d⟩' % r[:5] for r in dr] or ['⟨0, 0, 0, 0, 0⟩'], 'dr' + t, 'ELT1UN.LT EBF2J.TabV1.Dr', 512)
        l2, c2 = pieces([four(r[5]) for r in dr] or ['⟨0, 0, 0, 1⟩'], 'w' + t, 'ELT1UN.LT Wt', 512)
        l3, c3 = pieces(['[%s]' % ', '.join('(%d, %d)' % p for p in l) for l in nb], 'nb' + t, 'ELT1UN.LT (List (ℕ × ℕ))', 128)
        e1, p1 = each('dr' + t, 'sh' + t, c1, 512, 'fun e r => drX gl%s ct%s dr%s %d %d e r ((w%s).get e)' % (t, t, t, n, nc, t))
        e2, p2 = each('nb' + t, 'sw' + t, c3, 128, 'fun i l => walkH ((hw%s).get i) i (okf ct%s dr%s %d (%d + %d) i l) hw%s 0' % (t, t, t, nc, nc, nd, t))
        T = ' = true := by decide +kernel'
        L += l1 + l2 + l3 + ['theorem sx%s : slabX gp%s %d %d %d ix%s gl%s ct%s wc%s %d' % (t, g, N, xa, xb, t, t, t, t, n) + T,
                             'theorem sa%s : ((Nat.beq %d (hw%s).size && (hw%s).wf) && (Nat.beq %d (gl%s).size && (gl%s).wf))' % (t, n, t, t, n, t, t) + T,
                             'theorem sb%s : (gl%s).allI (fun i r => okR r && hullOK r ((hw%s).get i)) 0' % (t, t, t) + T,
                             'theorem se%s : ((Nat.beq %d (ct%s).size && (ct%s).wf) && (Nat.beq %d (nb%s).size && (nb%s).wf))' % (t, nc, t, t, n, t, t) + T,
                             'theorem sf%s : (ct%s).allI (fun _ c => Nat.blt c.1 %d && Nat.blt c.2 %d) 0' % (t, t, n, n) + T]
        if nd:
            L += ['theorem sg%s : (Nat.beq %d (dr%s).size && (dr%s).wf)' % (t, nd, t, t) + T] + e1
        L += e2 + ['theorem st%s : tabX gl%s hw%s ct%s dr%s w%s nb%s %d %d %d = true := ' % (t, t, t, t, t, t, t, n, nc, nd) + ('tabP sa%s sb%s se%s sf%s sg%s %s %s' % (t, t, t, t, t, p1, p2) if nd else 'tabP0 sa%s sb%s se%s sf%s %s' % (t, t, t, t, p2)),
                   'theorem sc%s : (ct%s).All (fun _ c => Agr G%s ((ix%s).get c.1) ((ix%s).get c.2)) 0 := ' % (t, t, g, t, t) + over(pf, lambda m, a, b: '(all_nd %s %s)' % (a, b)),
                   '/-- **slab %d of sheet %s**: all cells hold the same zeros wherever they meet -/' % (int(t.split('_')[1]), u), 'theorem S%s : SlabF gp%s G%s %d %d %d := slab4 ge%s o%s sx%s st%s sc%s' % (t, g, g, N, xa, xb, g, g, t, t, t)]
        key = lambda n: str(int(n[1:])) if re.match(r'C\d+$', n) else n
        lib, ro = s.lib()
        what = 'slab %d of sheet %s: %d regions, %d contacts, %d derived pairs' % (int(t.split('_')[1]), u, n, nc, nd)
        return s.head(f, [lib, 'EJ1GJ.%s.G%s' % (s.z, g)] + ['EJ1GJ.%s.%s' % (s.z, x) for x in sorted(imp, key=key)], 'emitS', what, 'open EJ1GC.RG EJ1GC.CN EJ1GC.SL EJ1GC.TX' + ro, s.OPTS) + L

    def text(s, f, src):
        L = s.F(f, src) if f in s.file else s.C(f) if f in s.contact else s.G(f) if f[1:] in s.sheet and f[0] == 'G' else s.S(f)
        return '\n'.join(L + ['end EJ1GJ.%s' % s.z]) + '\n'

    def names(s):
        return [*s.file, *s.contact, *('G' + g for g in s.sheet), *s.slab]


def over(l, nd):
    """a balanced tree over the list l: the left part has the largest power of 2 below its length"""
    def go(a, b):
        if b - a == 1:
            return l[a]
        m = 1
        while 2 * m < b - a:
            m *= 2
        return nd(m, go(a, a + m), go(a + m, b))
    return go(0, len(l))


def tree(l):
    return over(['(.lf %s)' % x for x in l], lambda m, a, b: '(.nd %d %s %s)' % (m, a, b))


def stored():
    with tarfile.open(os.path.join(DATA, 'texts.tar.xz')) as t:
        return {m.name: t.extractfile(m).read() for m in t if m.isfile()}


def put(out, name, b):
    p = os.path.join(out, *name.split('.')) + '.lean'
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open('%s.%d' % (p, os.getpid()), 'wb') as f:
        f.write(b)
    os.replace(f.name, p)
    return name, hashlib.sha256(b).hexdigest()


def job(f):
    try:
        return put(OUT, 'EJ1GJ.%s.%s' % (ZONE.z, f), ZONE.text(f, SRC).encode())
    except (SystemExit, Exception) as e:                                       # told by the main process, which then ends with a code
        return 'EJ1GJ.%s.%s' % (ZONE.z, f), 'NOT WRITTEN: %s: %s' % (type(e).__name__, e)


if __name__ == '__main__':
    want, OUT, n = sys.argv[1], sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else 1
    sys.setrecursionlimit(10000)
    ask = None if want in ('ALL', 'LIST') else {l.split()[0] for l in open(want[1:], encoding='utf-8') if l.strip()} if want[0] == '@' else {want}
    st, bad, left = stored(), 0, set(ask or ())
    GAMMA, SRC = columns('gamma'), sources.Sources(OUT)                        # GAMMA: middle and half width of an interval of x -> the four numbers of the approximation of a cube root on it
    GAMMA = {r[:2]: r[2:] for r in zip(*(GAMMA[k] for k in ('c', 'h', 'g0', 'g1', 'g2', 'g3')))}
    for a in sorted(st):
        if want == 'LIST':
            print(a)
        elif ask is None or a in ask:
            if OUT != '-':
                print('%s\t%s' % put(OUT, a, st[a]), flush=True)
            left.discard(a)
    for z in ('M0', 'M1', 'P0', 'P1', 'U2'):                                    # one zone after the other
        if ask is not None and not any(a.startswith('EJ1GJ.%s.' % z) for a in left):
            continue
        ZONE = Zone(z)
        l = [f for f in ZONE.names() if ask is None or 'EJ1GJ.%s.%s' % (z, f) in left]
        left -= {'EJ1GJ.%s.%s' % (z, f) for f in l}
        if want == 'LIST':
            print('\n'.join('EJ1GJ.%s.%s' % (z, f) for f in l))
            continue
        if OUT == '-':                                                         # only which texts of other folders are read
            print(''.join(m + '\n' for m in sorted({ZONE.name[a][1] for f in l if f in ZONE.file for a in ZONE.file[f][0]})), end='')
            continue
        l.sort(key=lambda f: (0 if f in ZONE.slab else 1 if f in ZONE.file else 2, f))
        for f in l:                                                            # the lists of the sheets once, before the processes divide
            if f in ZONE.slab or f[1:] in ZONE.sheet:
                ZONE.cells(ZONE.slab[f][0] if f in ZONE.slab else f[1:])
        pool = multiprocessing.get_context('fork').Pool(n) if n > 1 and len(l) > 1 else None
        for r in pool.imap_unordered(job, l, chunksize=1 if len(l) < 40 * n else 4) if pool else map(job, l):
            wrong = r[1].startswith('NOT')
            bad += wrong
            print('%s\t%s' % r, file=sys.stderr if wrong else sys.stdout, flush=True)
        if pool:
            pool.close()
            pool.join()
    if left:
        raise SystemExit('this folder writes no file ' + sorted(left)[0])
    if bad:
        raise SystemExit('%d files were not written' % bad)
