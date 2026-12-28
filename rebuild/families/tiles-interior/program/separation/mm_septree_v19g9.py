#!/usr/bin/env python3

import argparse
import glob
import gzip
import itertools
import json
import os
import re
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mmglue_lib_v1 as GL
from mm_boxsrc_v1 import LIT, lit, unpack, up_sqrt
from mm_sepfix_v1 import upz
import sep_fast_v2 as SF

ap = argparse.ArgumentParser()
ap.add_argument('outdir'); ap.add_argument('outtag'); ap.add_argument('layers', nargs='+')
ap.add_argument('--fr', type=float, default=0.245)
ap.add_argument('--split', type=int, default=6)
ap.add_argument('--all', type=int, default=120)
ap.add_argument('--endblk', default='', help='ENDBLK_v1 json files, joined by commas')
ap.add_argument('--special', default='', help='json files of special tiles, joined by commas')
ap.add_argument('--endroom', action='store_true', help='for leaves with an outside group: distance of the other classes from (x, y) = (-u2, -u3)')
a = ap.parse_args()
t0 = time.time()
Q30, D13 = 1 << 30, 13
zi = lambda v: '(Int.ofNat (nat_lit %d))' % v if v >= 0 else '(Int.negSucc (nat_lit %d))' % (-v - 1)
nn = lambda v: '(nat_lit %d)' % v

def md(q):
    k, c0, c1, c2, c3, M1, M2, M3, r = q
    return '⟨%s, %s, %s, %s, %s, %s, %s, %s, %s⟩' % (nn(k), *('(%s, %s)' % (zi(x), zi(y)) for x, y in (c0, c1, c2, c3)), nn(M1), nn(M2), nn(M3), nn(r))

def rd(fn):

    def ex(m):
        w, n, x = int(m.group(1)), int(m.group(2)), lit(m.group(3))
        return '[' + ', '.join('(nat_lit %d)' % (x >> (w * k) & ((1 << w) - 1)) for k in range(n)) + ']'
    t = re.sub(r'\(MmDisc1\.PD\.unp (\d+) (\d+) (%s)\)' % LIT, ex, open(fn).read())
    return re.sub(r'MmDisc1\.PD\.unp (\d+) (\d+) (%s)' % LIT, ex, t)

def packed(body, cn, n):

    m = re.search(r'def %s_cen : List \(Int × Int\) := PTM\.Pack\.pairs LAY6\.s POS6 %d (?:\[(.*?)\]|(%s_cx))\n' % (cn, n, cn), body, re.S)
    t = m.group(1) if m.group(1) is not None else re.search(r'def %s_cx : List Nat := \[(.*?)\]\n' % cn, body, re.S).group(1)
    return [lit(u) for u in re.findall(LIT, t)]

class Tree:

    def __init__(s, spec, num):
        f, d, s.tag = spec.rsplit(':', 2)
        s.num = num
        T = json.load(gzip.open(f, 'rt') if f.endswith('.gz') else open(f))
        J = json.load(open(os.path.join(d, s.tag + '.json')))
        s.box, s.j, s.N = T['box'], T['j'], {n['id']: n for n in T['nodes']}
        s.end = set(T.get('end', []))
        s.outside = [(set(g['labels']), g['T0'], g['T1']) for g in T.get('outside', [])]
        if T.get('grp'):
            s.outside.append((set(T['grp']), 0, int(T['T_grp'] * Q30) + 4096))
        s.mods = J['modules']
        s.su = J.get('sharp_unit', 'SingOK4')
        assert re.fullmatch(r'SingOK(\d+|G[56]?)', s.su), s.su
        s.sb = J.get('sharp_block', 'MmGroup1.SharpBlkV1')
        s.tb = J.get('tb')
        s.kids = {}
        for n in T['nodes']:
            s.kids.setdefault(n['par'], []).append(n['id'])
        s.J = {t['node']: t for t in J['tiles']}
        cen = {}
        uf = os.path.join(d, 'units_%s.json.gz' % s.tag)
        UN = json.load(gzip.open(uf, 'rt'))['nodes'] if os.path.exists(uf) else None
        up5 = lambda h, n: [(unpack(int(h[2 * k], 16), 6), unpack(int(h[2 * k + 1], 16), 6)) for k in range(n)]
        DD = SF.disc_table(UN, up5, mdiscs, pdiscs, gdiscs) if UN is not None else None
        UN0 = UN
        if UN is not None:
            UN = {}
        for nd, u in (UN or {}).items():
            for c, (h, rad, fl) in u['C'].items():
                assert len(h) == 10 and len(rad) == 5, (nd, c)
                cen[int(nd), int(c)] = (up5(h, 5), [int(v) for v in rad])
        for fn in [] if UN0 is not None else sorted(glob.glob(os.path.join(d, 'MMU_%s_L*.lean' % s.tag))):
            src = rd(fn)
            for m in re.finditer(r'^namespace MMU\.%s\.n(\d+)\n(.*?)^end MMU\.%s\.n\1$' % (re.escape(s.tag), re.escape(s.tag)), src, re.S | re.M):
                nd, body = int(m.group(1)), m.group(2)
                for q in re.finditer(r'def C(\d+)_cen : List \(Int × Int\) := PTM\.Pack\.pairs LAY6\.s POS6 5 \[(.*?)\]\n', body, re.S):
                    w = [lit(u) for u in re.findall(LIT, q.group(2))]
                    rad = [lit(u) for u in re.findall(LIT, re.search(r'def C%s_rad : List Nat := \[(.*?)\]\n' % q.group(1), body).group(1))]
                    if len(w) != 10 or len(rad) != 5:
                        print('SEP_BAD', fn, nd, q.group(1), len(w), len(rad))
                        sys.exit(3)
                    cen[nd, int(q.group(1))] = ([(unpack(w[2 * k], 6), unpack(w[2 * k + 1], 6)) for k in range(5)], rad)
        s.TL = {}
        s.tmod = {}
        s.ok2 = {}
        flag = {}
        pd, gd = {}, {}
        sd = {}
        for nd, u in (UN or {}).items():
            for c, (h, rad, fl) in u['W'].items():
                assert len(h) == 10 and len(rad) == 5, (nd, c)
                sd[int(nd), int(c)] = (up5(h, 5), [int(v) for v in rad], [bool(v) for v in fl])
            for e, (h, rad, fl, sp_, rho) in u['Q'].items():
                assert len(h) == 20 and len(rad) == 10, (nd, e)
                pd[int(nd), tuple(int(v) for v in e.split('_'))] = (up5(h, 10), [int(v) for v in rad], [bool(v) for v in fl], int(sp_), int(rho))
            for e, (h, rad, fl, sp_, rho, tau) in u.get('G', {}).items():
                e = tuple(int(v) for v in e.split('_'))
                assert len(h) == 10 * len(e) and len(rad) == 5 * len(e), (nd, e)
                gd[int(nd), e] = (up5(h, 5 * len(e)), [int(v) for v in rad], [bool(v) for v in fl], int(sp_), int(rho), [int(v) for v in tau])
            for c, (h, rad, fl) in u['C'].items():
                flag[int(nd), int(c)] = [bool(v) for v in fl]
        for fn in [] if UN0 is not None else sorted(glob.glob(os.path.join(d, 'MMU_%s_W*.lean' % s.tag))):
            src = rd(fn)
            for nd, body in re.findall(r'^namespace MMU\.%s\.n(\d+)\n(.*?)^end MMU\.%s\.n\d+$' % (re.escape(s.tag), re.escape(s.tag)), src, re.S | re.M):
                for q in re.finditer(r'def W(\d+) : MmDisc1\.B1\.SingT := ⟨⟨(\w+), (\w+), (\w+)⟩, ', body):
                    cn = 'W%s' % q.group(1)
                    w = packed(body, cn, 5)
                    rad = [lit(u) for u in re.findall(LIT, re.search(r'def %s_rad : List Nat := \[(.*?)\]\n' % cn, body).group(1))]
                    assert len(w) == 10 and len(rad) == 5, (fn, cn)
                    sd[int(nd), int(q.group(1))] = ([(unpack(w[2 * k], 6), unpack(w[2 * k + 1], 6)) for k in range(5)], rad, [v == 'true' for v in q.group(2, 3, 4)])
        for fn in [] if UN0 is not None else sorted(glob.glob(os.path.join(d, 'MMU_%s_Q*.lean' % s.tag))):
            src = rd(fn)
            for nd, body in re.findall(r'^namespace MMU\.%s\.n(\d+)\n(.*?)^end MMU\.%s\.n\d+$' % (re.escape(s.tag), re.escape(s.tag)), src, re.S | re.M):
                for q in re.finditer(r'def Q(\d+)_(\d+) : MmDisc1\.B1\.PairT := ⟨⟨(\w+), (\w+), (\w+)⟩, (\d+), Q\d+_\d+_cen, Q\d+_\d+_rad, Q\d+_\d+_Y, (%s), ' % LIT, body):
                    cn = 'Q%s_%s' % q.group(1, 2)
                    w = packed(body, cn, 10)
                    rad = [lit(u) for u in re.findall(LIT, re.search(r'def %s_rad : List Nat := \[(.*?)\]\n' % cn, body).group(1))]
                    assert len(w) == 20 and len(rad) == 10, (fn, cn)
                    pd[int(nd), (int(q.group(1)), int(q.group(2)))] = ([(unpack(w[2 * k], 6), unpack(w[2 * k + 1], 6)) for k in range(10)], rad, [v == 'true' for v in q.group(3, 4, 5)],
                                                                     int(q.group(6)), lit(q.group(7)))
        for m in s.mods:
            if re.fullmatch(r'MMU_%s_T\d+' % re.escape(s.tag), m):
                for nd, body in re.findall(r'^namespace MMU\.%s\.n(\d+)\n(.*?)^end MMU\.%s\.n\d+$' % (re.escape(s.tag), re.escape(s.tag)), rd(os.path.join(d, m + '.lean')), re.S | re.M):
                    s.ok2[int(nd)] = ('SingOK2' in J['sings_form']) if J.get('sings_form') else 'theorem SINGS_ok : ∀ q ∈ SINGS, MmDisc1.B1.SingOK2 ' in body
                    for pl, c in [] if UN0 is not None else re.findall(r'⟨0, ([^,]*?|⟨[^⟩]*⟩), C(\d+)_cen', re.search(r'def BOXT .*', body).group(0)):
                        b = [q == 'true' for q in re.findall(r'true|false', pl)] or [False] * 3
                        assert len(b) == 3, pl
                        flag[int(nd), int(c)] = b
        for i, t in s.J.items():
            ix = {c: k for k, c in enumerate(t['classes'])}
            x = {q: t[q] for q in ('m1c', 'm2c', 'hq', 'Tc', 'dT', 'u', 'g1', 'g2', 'gT', 'R')}
            x.update(cls=t['classes'], md=[DD['C', i, c] if DD is not None else mdiscs(*cen[i, c], flag[i, c]) for c in t['classes']], need=[set() for c in t['classes']], nosep=sorted((ix[p], ix[q]) for p, q in t.get('nosep', [])), base='MMU.%s.n%d' % (s.tag, i), tb=('MMU.%s.n%d.%s' % (s.tag, i, s.tb)) if s.tb else 'of8R MMU.%s.n%d.BOX MMU.%s.n%d.TILE' % (s.tag, i, s.tag, i),
                     name='%d_%d' % (num, i))
            x['labs'] = [(c,) for c in t['classes']]
            s.TL[i] = [x] if t['classes'] else []
            sp, ss = {tuple(q) for q in t.get('sharp_pairs', [])}, set(t.get('sharp', []))
            for sh, sx in ((False, 'p'), (True, 'q')):
                z = {q: x[q] for q in ('m1c', 'm2c', 'hq', 'Tc', 'dT', 'u', 'g1', 'g2', 'gT', 'R', 'base', 'tb')}
                els = [(q['i'], q['k']) for q in t.get('pairs', []) if ((q['i'], q['k']) in sp) == sh]
                n = len(els)
                if not n:
                    continue
                if any(q.get('kd') in (5, 6, 7, 8) for q in t.get('pairs', []) if ((q['i'], q['k']) in sp) == sh):
                    spm_ = any(q.get('kd') == 7 for q in t.get('pairs', []) if ((q['i'], q['k']) in sp) == sh); sps_ = any(q.get('kd') == 8 for q in t.get('pairs', []) if ((q['i'], q['k']) in sp) == sh); z.update(spl='8' if sps_ else '7' if spm_ else '6', blk='MmMid2.PairCrossG1' if sps_ else 'MmMid2.PairSplitG2' if spm_ else 'MmMid2.PairSplitG1')
                z.update(pair=True, sharp=sh, labs=els, md=[DD['Q', i, e] if DD is not None else pdiscs(*pd[i, e]) for e in els], need=[set() for e in els], nosep=[(p, q) for q in range(n) for p in range(q)], name='%d_%d%s' % (num, i, sx))
                s.TL[i].append(z)
            els = [tuple(q['labels']) for q in t.get('groups', [])]
            if els:
                z = {q: x[q] for q in ('m1c', 'm2c', 'hq', 'Tc', 'dT', 'u', 'g1', 'g2', 'gT', 'R', 'base', 'tb')}
                n = len(els)
                nr_ = all(q.get('nrm') for q in t['groups'])
                gx_ = any(q.get('lam') for q in t['groups'])
                z.update(grp=True, gnrm='X' if gx_ else nr_, sharp=True, blk='MmMid2.GrpMuG1' if gx_ else 'MmGrp.GrpNrmV1' if nr_ else 'MmGrp.GrpBlkV1', labs=els, md=[DD['G', i, e] if DD is not None else gdiscs(*gd[i, e]) for e in els], need=[set() for e in els], nosep=[(p, q) for q in range(n) for p in range(q)], name='%d_%dg' % (num, i))
                s.TL[i].append(z)
            for sh, sx in ((False, 's'), (True, 't')):
                z = {q: x[q] for q in ('m1c', 'm2c', 'hq', 'Tc', 'dT', 'u', 'g1', 'g2', 'gT', 'R', 'base', 'tb')}
                els = [(c,) for c in t.get('sings', []) if (c in ss) == sh]
                n = len(els)
                if not n:
                    continue
                z.update(sing=True, sharp=sh, okn=s.su[6:], blk=s.sb, ok2=s.ok2.get(i, False), labs=els, md=[DD['W', i, e[0]] if DD is not None else mdiscs(*sd[i, e[0]]) for e in els], need=[set() for e in els], nosep=[(p, q) for q in range(n) for p in range(q)], name='%d_%d%s' % (num, i, sx))
                s.TL[i].append(z)
        for m in s.mods:
            if re.fullmatch(r'MMU_%s_T\d+' % re.escape(s.tag), m):
                for q in re.findall(r'^namespace MMU\.%s\.n(\d+)$' % re.escape(s.tag), rd(os.path.join(d, m + '.lean')), re.M):
                    s.tmod[int(q)] = m
        s.AT = {}
        for q in T.get('attach', []):
            y = [x for x in s.TL.get(q['node'], []) if x['name'] == '%d_%d%s' % (num, q['node'], q['kind'])]
            assert len(y) == 1 and not y[0].get('moved'), ('attach', q['node'], q['kind'])
            y[0]['moved'] = True
            for j in q['at']:
                s.AT.setdefault(j, []).append((q['node'], y[0]))

def mdiscs(cen, rad, flag):

    row = []
    lin = (0, 1, D13, D13 * D13)
    for k in range(5):
        re_, im_ = cen[k]
        q = [(re_.get(s, 0), im_.get(s, 0)) for s in lin]
        eps = sum(abs(x) for s, x in re_.items() if s not in lin) + sum(abs(x) for s, x in im_.items() if s not in lin)
        row.append((k + 3 if k >= 2 and flag[k - 2] else k, q[0], q[1], q[2], q[3], 0, 0, 0, eps + rad[k]))
    return row

def gdiscs(cen, rad, flag, sep, rho, tau):

    k = len(cen) // 5
    O, lin, row = 1 << 60, (0, 1, D13, D13 * D13), []
    l1 = lambda m: sum(abs(v) for v in m[0].values()) + sum(abs(v) for v in m[1].values())
    for j in range(5):
        if j == sep:
            v, e = [({0: tau[0]}, {0: tau[1]}), ({0: O}, {}), ({}, {})][:k], [0] * k
        else:
            p = k * ((j if j < sep else j - 1) + 1)
            v, e = cen[p:p + k], rad[p:p + k]
        h = [l1(v[i]) + e[i] for i in range(k)]
        hr = h[1] * rho // O + 1 if k == 2 else (h[1] * rho * O + h[2] * rho * rho) // (O * O) + 1
        re_, im_ = v[0]
        q = [(re_.get(s, 0), im_.get(s, 0)) for s in lin]
        eps = sum(abs(x) for s, x in re_.items() if s not in lin) + sum(abs(x) for s, x in im_.items() if s not in lin)
        row.append((j + 3 if j >= 2 and flag[j - 2] else j, q[0], q[1], q[2], q[3], 0, 0, 0, eps + e[0] + hr + 8))
    return row

def pdiscs(cen, rad, flag, sep, rho):

    O, DS = 1 << 60, 13
    ex = lambda s: (s % DS, s // DS % DS, s // (DS * DS))
    cz = lambda re_, im_: {s: (re_.get(s, 0), im_.get(s, 0)) for s in set(re_) | set(im_)}
    l1 = lambda m: sum(abs(a) + abs(b) for a, b in m.values())
    pos = lambda j: 2 * ((j if j < sep else j - 1) + 1)
    r1, er1 = cz(*cen[1]), rad[1]
    R1_ = [(u, sum(ex(u)), c, d) for u, (c, d) in r1.items()]
    out = []
    for k in range(5):
        c0, e0 = ({}, 0) if k == sep else (cz(*cen[pos(k)]), rad[pos(k)])
        c1, e1 = ({0: (O, 0)}, 0) if k == sep else (cz(*cen[pos(k) + 1]), rad[pos(k) + 1])
        MR, MI, drop = {}, {}, 0
        for s, (a, b) in c1.items():
            m_ = 6 - sum(ex(s))
            for u, du, c, d in R1_:
                re_, im_ = a * c - b * d, a * d + b * c
                if du > m_:
                    drop += abs(re_) + abs(im_)
                else:
                    u += s
                    MR[u] = MR.get(u, 0) + re_
                    MI[u] = MI.get(u, 0) + im_
        M = {s: (a // O, MI[s] // O) for s, a in MR.items()}
        for s, (a, b) in c0.items():
            x, y = M.get(s, (0, 0))
            M[s] = (x + 2 * a, y + 2 * b)
        lin = (0, 1, DS, DS * DS)
        c = [tuple(v // 2 for v in M.get(s, (0, 0))) for s in lin]
        e = 2 * e0 + (l1(c1) * er1 + l1(r1) * e1 + e1 * er1 + drop) // O + 4096
        r = (sum(abs(a) + abs(b) for s, (a, b) in M.items() if s not in lin) + e) // 2 + (l1(c1) + e1) * rho // (2 * O) + 4096
        out.append((k + 3 if k >= 2 and flag[k - 2] else k, c[0], c[1], c[2], c[3], 0, 0, 0, r + r // (1 << 30)))
    return out

num = [0]

def mk(spec):
    num[0] += 1
    return Tree(spec, num[0])

LAY = [[mk(q) for q in layer.split(',')] for layer in a.layers]

EBL, ENDWHY = [], []
for f in filter(None, a.endblk.split(',')):
    J = json.load(open(f))
    assert J['format'] == 'ENDBLK_v1', f
    y = {q: J[q] for q in ('m1c', 'm2c', 'hq', 'Tc', 'dT', 'R', 'box', 'root', 'module', 'blk', 'ok')}
    y.update({q: tuple(J[q]) for q in ('u', 'g1', 'g2', 'gT')})
    rows = [[(d[0], tuple(d[1]), tuple(d[2]), tuple(d[3]), tuple(d[4]), d[5], d[6], d[7], d[8]) for d in row] for row in J['mv']]
    assert len(rows) == len(J['labels']) and all([d[0] for d in row][:2] == [0, 1] for row in rows), f
    y.update(labs=[(c,) for c in J['labels']], md=rows, mv=rows, need=[set() for _ in rows], name='E%d' % len(EBL), D0=[])
    EBL.append(y)

SPL = []
for f in filter(None, a.special.split(',')):
    J = json.load(open(f))
    tag, kd = os.path.basename(f)[:-5], J['kind'].rstrip('+-')
    src = open(os.path.join(os.path.dirname(f), 'MMX_%s_T.lean' % tag)).read()
    c, r = J['cell'], J['rough']
    pr = r'\((-?\d+), (-?\d+)\)'
    rows = [[(int(d[0]),) + tuple((int(d[1 + 2 * k]), int(d[2 + 2 * k])) for k in range(4)) + tuple(int(v) for v in d[9:13])
             for d in re.findall(r'⟨(\d+), %s, %s, %s, %s, (\d+), (\d+), (\d+), (\d+)⟩' % (pr, pr, pr, pr), row)]
            for row in re.search(r'def MD : List \(List MmGroup1\.MDisc\) := \[(.*?)\]\n\n', src, re.S).group(1).split('],\n')]
    assert len(rows) == 4 and all(len(row) >= 5 for row in rows) and (c[3] + c[4]) % 2 == 0, f
    Tc, dT = (int(re.search(r'\n  %s := (\d+)' % k, src).group(1)) for k in ('Tc', 'dT'))
    ru = [int(v) for v in re.search(r'\n  r := ⟨%s⟩' % ', '.join([r'\(?(-?\d+)\)?'] * 9), src).groups()]
    SPL.append(dict(tag=tag, kind=kd, m1c=c[0], m2c=c[1], hq=c[2], Tc=Tc, dT=dT, u=tuple(ru[0:2]), g1=tuple(ru[2:4]), g2=tuple(ru[4:6]), gT=tuple(ru[6:8]), R=ru[8], md=rows, mv=rows, need=[set() for _ in rows], D0=[],
                    labs=[('X%d' % k,) for k in range(4)], name='X_%s' % tag, module='MMX_%s_T' % tag))

# ------------------------------------------------------------------ exact mirror of atCell / apLD
def at_cell(x, c, q):
    k, c0, c1, c2, c3, _, _, _, r = q
    n1, n2, n3, h, d = c[0] - x['m1c'], c[1] - x['m2c'], c[3] - x['Tc'], x['hq'], x['dT']
    return (k, tuple(c0[e] + ((c1[e] * n1 + c2[e] * n2) // h + (c3[e] * n3) // d) for e in (0, 1)), tuple(c1[e] * c[2] // h for e in (0, 1)),
            tuple(c2[e] * c[2] // h for e in (0, 1)), tuple(c3[e] * c[4] // d for e in (0, 1)), r)

def ap1(d, e, sg):
    E = sum(upz(d[k][0] - sg * e[k][0], d[k][1] - sg * e[k][1]) for k in (2, 3, 4)) + d[5] + e[5] + 20
    return E * E < (d[1][0] - sg * e[1][0]) ** 2 + (d[1][1] - sg * e[1][1]) ** 2

def ap_neg(d, e):

    return d[0] == e[0] and ap1(d, e, 1 if d[0] <= 1 else -1)

def ldr(d):
    return d[5] + upz(*d[2]) + upz(*d[3]) + upz(*d[4]) + 10

def mix(d, e, sg):

    if not ((2 <= d[0] <= 4 and e[0] == d[0] + 3) or (2 <= e[0] <= 4 and d[0] == e[0] + 3)):
        return False
    p, q, a_, b_ = ldr(d), ldr(e), d[1], e[1]
    E = p * upz(*b_) + q * upz(*a_) + p * q
    return E * E < (a_[0] * b_[0] - a_[1] * b_[1] - sg * (1 << 120)) ** 2 + (a_[0] * b_[1] + a_[1] * b_[0]) ** 2

def ap_ext(R, S, x, i, y, j):

    f = [(d, e) for d in R for e in S if d[0] == e[0]]
    dif = next((d[0] for d, e in f if ap1(d, e, 1)), None)
    neg = next((d[0] for d, e in f if ap1(d, e, 1 if d[0] <= 1 or d[0] in (8, 9) else -1)), None)
    if dif is not None and neg is not None:
        if PASS[0] == 1:
            for k in (dif, neg):
                if 2 <= k <= 7:
                    y['need'][j].add(k if k <= 4 else k - 3)
        return True
    l1 = lambda d: abs(d[1][0]) + abs(d[1][1]) + ldr(d)
    return any((d[0], e[0]) in ((1, 8), (8, 1)) and l1(d) * l1(e) < 1 << 120 for d in R for e in S)

PASS = [1]
WIDE = [False]

def ap_pair(R, S, x, i, y, j, wide=True):

    f = [(d, e) for d in R for e in S if d[0] == e[0]]
    dif = next((d[0] for d, e in f if ap1(d, e, 1)), None)
    if dif is not None and dif <= 1:
        return True
    neg = next((d[0] for d, e in f if ap_neg(d, e)), None)
    if (dif is None or neg is None) and wide:
        g = [(d, e) for d in R for e in S if d[0] != e[0]]
        if dif is None:
            dif = next((min(d[0], e[0]) for d, e in g if mix(d, e, 1)), None)
        if neg is None:
            neg = next((min(d[0], e[0]) for d, e in g if mix(d, e, -1)), None)
        if dif is not None and neg is not None:
            WIDE[0] = True
    if dif is None or neg is None:
        return False
    if PASS[0] == 1:
        for k in (dif, neg):
            if k >= 2:
                k = k if k <= 4 else k - 3
                x['need'][i].add(k)
                y['need'][j].add(k)
    return True

class Cell:

    def __init__(s, cell):
        assert (cell[3] + cell[4]) % 2 == 0 and cell[4] > cell[3], cell
        s.cell, s.c, s.memo = cell, (cell[0], cell[1], cell[2], (cell[3] + cell[4]) // 2, (cell[4] - cell[3]) // 2), {}
        s.amemo = {}

    def at(s, x, key):
        if x['name'] not in s.amemo:
            s.amemo[x['name']] = SF.at(x, s.c, key)
        return s.amemo[x['name']]

    def reg(s, x, k):
        key = (x['name'], k)
        if key not in s.memo:
            s.memo[key] = [at_cell(x, s.c, q) for q in (x['md'] if PASS[0] == 1 else x['mv'])[k]]
        return s.memo[key]

    def still(s, K, D):
        if len(D) > 12:
            D = SF.left(s, K, D, 'md' if PASS[0] == 1 else 'mv')
        return [q for q in D if not ap_pair(s.reg(K[q[0]], q[1]), s.reg(K[q[2]], q[3]), K[q[0]], q[1], K[q[2]], q[3])]

    def cross(s, K, y):
        out = []
        for i, b, j in SF.cross(s, K, y, 'md' if PASS[0] == 1 else 'mv'):
            if not ap_pair(s.reg(y, i), s.reg(K[b], j), y, i, K[b], j):
                out.append((len(K), i, b, j))
        return out

    def own(s, K, y):
        D0 = SF.own(s, y, y['D0'], 'md' if PASS[0] == 1 else 'mv') if len(y['D0']) > 12 else y['D0']
        return [(len(K), q[1], len(K), q[0]) for q in D0 if not ap_pair(s.reg(y, q[1]), s.reg(y, q[0]), y, q[1], y, q[0])]

def meet(p, q):

    if p is None:
        return q
    if q[2] <= p[2]:
        s, b = q, p
    else:
        s, b = p, q
    in1 = b[0] - b[2] <= s[0] - s[2] and s[0] + s[2] <= b[0] + b[2] and b[1] - b[2] <= s[1] - s[2] and s[1] + s[2] <= b[1] + b[2]
    if not in1:

        apart = s[0] + s[2] <= b[0] - b[2] + 8 or b[0] + b[2] <= s[0] - s[2] + 8 or s[1] + s[2] <= b[1] - b[2] + 8 or b[1] + b[2] <= s[1] - s[2] + 8
        if not apart:
            print('SEP_BAD mass boxes overlap but are not nested', p, q)
            sys.exit(3)
        return None
    lo, hi = max(p[3], q[3]), min(p[4], q[4])
    return (s[0], s[1], s[2], lo, hi) if lo < hi else None

# ------------------------------------------------------------------ the walk
HELD = []
L, LEAVES, BADL, STAT = [], [], [], dict(pairs=0, retest=0, splits=0, states=0, wide=0, endcuts=0)
ROOM = []
WHY = []
MODS, DONE = [], set()
vis = [0]
lst = lambda D: '[%s]' % ', '.join('(%d, %d, %d, %d)' % q for q in D)
DK = '(by decide +kernel)'
cel_lean = lambda c: '⟨%d, %d, %d, %d, %d⟩' % c

def wd():

    STAT['wide'] += WIDE[0]
    return '2' if WIDE[0] else ''

def tile_defs(T, i, x):
    n = x['name']
    if n in DONE:
        return
    DONE.add(n)
    if T.tmod[i] not in MODS:
        MODS.append(T.tmod[i])
    mv = 'noncomputable def MV%s : List (List MDisc) := [%s]' % (n, ',\n  '.join('[%s]' % ', '.join(md(q) for q in row) for row in x.get('mv', [])))
    b = x['base']
    if x.get('pair'):
        L.extend([mv, '', '/-- the pairs of classes %s in one tube each -/' % ', '.join('%d + %d' % e for e in x['labs']),
                  'noncomputable def TP%s : TileP := ⟨%s, %s.PAIRS%s, MV%s⟩' % (n, x['tb'], b, '3' if x['sharp'] else '', n), '',
                  'noncomputable def TS%s : Blk := ofP TP%s' % (n, n), '',
                  ('theorem TS%s_ok : TS%s.OK := MmMid2.ofP_okG' % (n, n) + (x.get('spl') or '') + ' %s.HI (y := TP%s) %s.TB_ok rfl rfl (baseOn_of_tileU %s.TILEH_ok) ⟨rfl, rfl, rfl⟩ rfl %s.PAIRS3_ok %s' % (b, n, b, b, b, DK) if T.su.startswith('SingOKG') else
                   'theorem TS%s_ok : TS%s.OK := ofP_ok5 (y := TP%s) %s.TB_ok rfl rfl (baseOn_of_tileU %s.TILEH_ok) ⟨rfl, rfl, rfl⟩ rfl %s.PAIRS3_ok %s' % (n, n, n, b, b, b, DK)) if x['sharp'] else
                  'theorem TS%s_ok : TS%s.OK := ofP_ok (y := TP%s) %s.TB_ok %s.PAIRS_ok %s' % (n, n, n, b, b, DK), ''])
        return
    if x.get('grp'):
        L.extend([mv, '', '/-- the groups of classes %s in one tube each -/' % ', '.join(' + '.join(str(c) for c in e) for e in x['labs']),
                  'noncomputable def TG%s : MmGrp.TileGr := ⟨%s, %s.GRPS3, MV%s⟩' % (n, x['tb'], b, n), '',
                  'noncomputable def TS%s : Blk := MmGrp.ofG TG%s' % (n, n), '',
                  'theorem TS%s_ok : TS%s.OK := MmGrp.%s %s.HI (y := TG%s) %s.TB_ok rfl rfl (baseOn_of_tileU %s.TILEH_ok) ⟨rfl, rfl, rfl⟩ rfl %s %s %s.GRPS3_ok %s' % (n, n, 'ofG_okX' if x.get('gnrm') == 'X' else 'ofG_okN' if x.get('gnrm') else 'ofG_ok', b, n, b, b, DK, DK, b, DK), ''])
        return
    if x.get('sing'):
        L.extend([mv, '', '/-- the classes %s, each in a tube with the division-free kill -/' % ', '.join('%d' % e for e in x['labs']),
                  'noncomputable def TQ%s : TileQ := ⟨%s, %s.SINGS%s, MV%s⟩' % (n, x['tb'], b, '3' if x['sharp'] else '', n), '',
                  'noncomputable def TS%s : Blk := ofQ TQ%s' % (n, n), '',
                  ('theorem TS%s_ok : TS%s.OK := MmMid2.ofQ_ok%s %s.HI (y := TQ%s) %s.TB_ok rfl rfl (baseOn_of_tileU %s.TILEH_ok) ⟨rfl, rfl, rfl⟩ rfl %s %s %s.SINGS3_ok %s' % (n, n, x['okn'], b, n, b, b, DK, DK, b, DK) if x['okn'][:1] == 'G' else
                   'theorem TS%s_ok : TS%s.OK := ofQ_ok%s (y := TQ%s) %s.TB_ok rfl rfl (baseOn_of_tileU %s.TILEH_ok) ⟨rfl, rfl, rfl⟩ rfl %s.SINGS3_ok %s' % (n, n, x['okn'], n, b, b, b, DK)) if x['sharp'] else
                  'theorem TS%s_ok : TS%s.OK := ofQ_ok%s (y := TQ%s) %s.TB_ok %s.SINGS_ok %s' % (n, n, '2' if x['ok2'] else '', n, b, b, DK), ''])
        return
    L.extend([mv, '', 'noncomputable def TK%s : TileK := ⟨%s, MV%s, [%s]⟩' % (n, x['tb'], n, ', '.join('(%d, %d)' % q for q in x['D0'])), '',
              'noncomputable def TS%s : Blk := ofK TK%s' % (n, n), '', 'theorem TS%s_ok : TS%s.OK := ofK_ok (x := TK%s) %s.TB_ok %s %s' % (n, n, n, b, DK, DK), ''])

GLUE = {}

def glue_tile(cell, K):

    k = (tuple(cell), tuple(x['name'] for x in K))
    if k not in GLUE:
        w0 = STAT.get('wideglue', 0)
        t, why = glue_tile0(cell, K)
        GLUE[k] = (t, why, STAT.get('wideglue', 0) - w0)
        return (dict(t) if t else None), why
    t, why, w = GLUE[k]
    if w:
        STAT['wideglue'] = STAT.get('wideglue', 0) + w
    return (dict(t) if t else None), why

def glue_tile0(cell, K):

    x = min(reversed(K), key=lambda z: (z['hq'], z['dT'])) if any(T.AT for y in LAY for T in y) else K[-1]
    c = (cell[0] - cell[2], cell[0] + cell[2], cell[1] - cell[2], cell[1] + cell[2], cell[3], cell[4])
    m = GL.cen_model(x, *c).c
    t, info = GL.tile_of(tuple(cell), u=complex(m[0], m[1]) / GL.S40, fr=a.fr)
    c6 = GL.box6(t)
    need = 0
    for x in K:
        if not GL.in_ok(x, c6):
            return None, 'cell of the leaf not in the cell of tile %s' % x['name']
        need = max(need, -(-(GL.cen_model(x, *c6).sub(GL.cen_model(t, *c6)).hi() + x['R'] * 1024) // 1024))
    if need > t['R']:

        if need > t['R'] * 0.6 / a.fr:
            return None, 'rough tube of a tile (needs R %d) not in the glue tube (R %d)' % (need, t['R'])
        t['R'] = need
        STAT['wideglue'] = STAT.get('wideglue', 0) + 1
    return t, None

def end_block(C, K, t, miss):

    c6, notes = GL.box6(t), []
    for y in EBL:
        if (y['box'], y['root'], len(y['labs'])) != (LAY[0][0].box, LAY[0][0].j, len(miss)) or not GL.in_ok(y, c6) or (y['Tc'] - y['dT'] > 8 and {q for (q,) in y['labs']} != miss):
            continue
        if GL.cen_model(y, *c6).sub(GL.cen_model(t, *c6)).hi() + y['R'] * 1024 > t['R'] * 1024:
            why = 'its rough tube (R %d) is not in the glue tube (R %d)' % (y['R'], t['R'])
        else:
            q = C.cross(K, y)
            if not q:
                return y
            why = 'classes not apart: %s' % [(y['labs'][i], K[b]['labs'][j]) for _, i, b, j in q[:6]]
        notes.append('ENDWHY block %s on leaf %s: %s' % (y['blk'], C.cell, why))
    if EBL and PASS[0] == 2:
        ENDWHY.extend(notes or ['ENDWHY leaf %s: no END block holds this cell' % (C.cell,)])
    return None

def end_pieces(cell):

    m1, m2, h, T0, T1 = cell
    E = [y for y in EBL if (y['box'], y['root']) == (LAY[0][0].box, LAY[0][0].j)]
    if any(abs(m1 - y['m1c']) + h <= y['hq'] and abs(m2 - y['m2c']) + h <= y['hq'] and y['Tc'] - y['dT'] <= T0 and T1 <= y['Tc'] + y['dT'] for y in E):
        return None
    E = [y for y in E if abs(m1 - y['m1c']) + 8 < h + y['hq'] and abs(m2 - y['m2c']) + 8 < h + y['hq'] and max(T0, y['Tc'] - y['dT']) + 8 < min(T1, y['Tc'] + y['dT'])]
    for y in E:
        lo, hi = y['Tc'] - y['dT'], y['Tc'] + y['dT']
        for m in (lo + (lo - T0) % 2, hi - (hi - T0) % 2):
            if T0 + 8 < m < T1 - 8:
                return [(m1, m2, h, T0, m), (m1, m2, h, m, T1)]
    if any(y['hq'] < h for y in E):
        if h % 2 == 0:
            return [(m1 + s1 * h // 2, m2 + s2 * h // 2, h // 2, T0, T1) for s1 in (-1, 1) for s2 in (-1, 1)]
        r = (h + 1) // 2
        return [(m1 + s1 * (h - r), m2 + s2 * (h - r), r, T0, T1) for s1 in (-1, 1) for s2 in (-1, 1)]
    return None

def special(C, K, t):

    c6 = GL.box6(t)
    for y in SPL:
        if not GL.in_ok(y, c6):
            continue
        if GL.cen_model(y, *c6).sub(GL.cen_model(t, *c6)).hi() + y['R'] * 1024 > t['R'] * 1024:
            why = 'its rough tube (R %d) is not in the glue tube (R %d)' % (y['R'], t['R'])
        else:
            q = [(k, K[b]['labs'][j]) for k in range(4) for b in range(len(K)) for j in range(len(K[b]['labs'])) if not ap_ext(C.reg(y, k), C.reg(K[b], j), y, k, K[b], j)]
            if not q:
                return y
            why = 'classes not apart: %s' % q[:6]
        if PASS[0] == 2:
            ENDWHY.append('ENDWHY special tile %s on leaf %s: %s' % (y['tag'], C.cell, why))
    return None

class St:

    __slots__ = ('v', 'kv', 'K', 'D')

    def __init__(s, v, kv, K, D):
        s.v, s.kv, s.K, s.D = v, kv, K, D

def out_sets(T, miss, cell):

    if not hasattr(T, 'osets'):
        d = {}
        for g, t0, t1 in T.outside:
            if g:
                d.setdefault(tuple(sorted(g)), set()).add((t0, t1))
        T.osets = [(g, frozenset(g), sorted(v)) for g, v in sorted(d.items())]
    return [g for g, s, v in T.osets if s <= miss and any(t0 - 8 <= cell[3] and cell[4] <= t1 + 8 for t0, t1 in v)]

def groups_out(miss, cell):

    T = LAY[0][0]
    O = [set(g) for g in out_sets(T, miss, cell)]

    def cover(S, G):

        G = [g for g in G if g <= S]
        for n in range(len(G) + 1):
            for q in itertools.combinations(G, n):
                if sum(map(len, q)) == len(S) and set().union(*q) == S:
                    return [sorted(g) for g in q]
        return None
    r = cover(miss, ([T.end] if T.end else []) + O)
    if r is None and T.end and cell[3] < Q30 // 14:

        e = miss & T.end
        q = cover(miss - e, O)
        r = [sorted(e)] + q if e and q is not None else None
    return r or None

def bad(node, cell, why):

    m1, m2, h = cell[:3]
    if (m1 - h) + 2 * (m2 - h) > Q30 or 15 * (m1 + h) < Q30 or 15 * (m2 + h) < Q30:
        STAT['outside'] = STAT.get('outside', 0) + 1
        return
    BADL.append((node, cell, why))

def leaf(cell, st, depth, node):
    cls = [c for x in st.K for e in x['labs'] for c in e]
    if len(cls) != len(set(cls)):
        bad(node, cell, ('classes twice: %s' % sorted({c for c in cls if cls.count(c) > 1})))
        return
    miss = set(range(120)) - set(cls)
    grp = groups_out(miss, cell) if len(cls) < a.all else None
    out = bool(grp)
    spc = bool(SPL) and len(miss) == 4
    if len(cls) < a.all and not out and not spc:
        bad(node, cell, ('classes missing: %s' % sorted(miss)))
        return
    C = Cell(cell)
    WIDE[0] = False
    D1 = C.still(st.K, st.D)
    w2 = wd()
    STAT['retest'] += len(st.D)
    vis[0] += 1
    v = vis[0]

    def gaps(q):
        out = []
        for d in C.reg(st.K[q[0]], q[1]):
            for e in C.reg(st.K[q[2]], q[3]):
                if d[0] == e[0]:
                    u = [upz(d[k][0] - e[k][0], d[k][1] - e[k][1]) for k in (2, 3, 4)]
                    out.append((abs(complex(d[1][0] - e[1][0], d[1][1] - e[1][1])), sum(u), d[5], e[5], u))
                elif abs(d[0] - e[0]) == 3 and min(d[0], e[0]) >= 2:
                    z1, z2 = complex(*d[1]) / 2 ** 60, complex(*e[1]) / 2 ** 60
                    u = [upz(*d[k]) * abs(z2) + upz(*e[k]) * abs(z1) for k in (2, 3, 4)]
                    out.append((min(abs(z1 * z2 - 1), abs(z1 * z2 + 1)) * 2 ** 60, sum(u), d[5] * abs(z2), e[5] * abs(z1), u))
        return out
    if D1 and depth < a.split and all(any(g[0] + g[1] > g[2] + g[3] for g in gaps(q)) for q in D1):
        w = [0, 0, 0]
        for q in D1:
            g = max(gaps(q), key=lambda g: g[0] - g[1] - g[2] - g[3])
            for k in range(3):
                w[k] += g[4][k]
        k = w.index(max(w))
        m1, m2, h, T0, T1 = cell
        if k == 2 and T1 - T0 >= 8:
            m = (T0 + T1) // 4 * 2
            parts = [(m1, m2, h, T0, m), (m1, m2, h, m, T1)]
        elif h % 2 == 0:
            parts = [(m1 + s1 * h // 2, m2 + s2 * h // 2, h // 2, T0, T1) for s1 in (-1, 1) for s2 in (-1, 1)]
        else:
            r = (h + 1) // 2
            parts = [(m1 + s1 * (h - r), m2 + s2 * (h - r), r, T0, T1) for s1 in (-1, 1) for s2 in (-1, 1)]
        STAT['splits'] += 1
        L.extend(['noncomputable def c%d : Cel := %s' % (v, cel_lean(C.c)), 'theorem S%d : SepAt c%d K%d %s := sepAt_down%s S%d A%d %s %s' % (v, v, st.kv, lst(D1), w2, st.v, st.kv, DK, DK), ''])
        s2 = St(v, st.kv, st.K, D1)
        for p in parts:
            leaf(p, s2, depth + 1, node)
        return
    pc = end_pieces(cell) if out and not D1 and len(grp) == 1 else None
    if pc:
        STAT['endcuts'] += 1
        L.extend(['noncomputable def c%d : Cel := %s' % (v, cel_lean(C.c)), 'theorem S%d : SepAt c%d K%d %s := sepAt_down%s S%d A%d %s %s' % (v, v, st.kv, lst(D1), w2, st.v, st.kv, DK, DK), ''])
        s2 = St(v, st.kv, st.K, D1)
        for p in pc:
            leaf(p, s2, depth, node)
        return
    if D1 and PASS[0] == 1:

        for q in D1[:4]:
            row = []
            for d in C.reg(st.K[q[0]], q[1]):
                for e in C.reg(st.K[q[2]], q[3]):
                    if d[0] == e[0]:
                        z1, z2 = complex(*d[1]) / 2 ** 60, complex(*e[1]) / 2 ** 60
                        row.append('k%d %.3f %.3f %.3f %.3f+%.3f' % (d[0], abs(z1 - z2), abs(z1 + z2), sum(upz(d[k][0] - e[k][0], d[k][1] - e[k][1]) for k in (2, 3, 4)) / 2 ** 60, d[5] / 2 ** 60, e[5] / 2 ** 60))
                    elif abs(d[0] - e[0]) == 3 and min(d[0], e[0]) >= 2:
                        z1, z2, p1, p2 = complex(*d[1]) / 2 ** 60, complex(*e[1]) / 2 ** 60, ldr(d) / 2 ** 60, ldr(e) / 2 ** 60
                        row.append('k%d*k%d |p-1| %.3f |p+1| %.3f err %.3f' % (d[0], e[0], abs(z1 * z2 - 1), abs(z1 * z2 + 1), p1 * abs(z2) + p2 * abs(z1) + p1 * p2))
            WHY.append('WHY %s %s in tiles %s %s kinds %s / %s: %s' % (st.K[q[0]]['labs'][q[1]], st.K[q[2]]['labs'][q[3]], st.K[q[0]]['name'], st.K[q[2]]['name'],
                       [d[0] for d in st.K[q[0]]['md'][q[1]]], [d[0] for d in st.K[q[2]]['md'][q[3]]], ' | '.join(row)))
    if D1:
        bad(node, cell, ('pairs open: %s' % [(st.K[q[0]]['labs'][q[1]], st.K[q[2]]['labs'][q[3]], 'tiles %s %s' % (st.K[q[0]]['name'], st.K[q[2]]['name']),
                                                     ' '.join('%.1e/%.1e/%.1e+%.1e' % tuple(x / 2 ** 60 for x in g[:4]) for g in gaps(q))) for q in D1][:12]))
        return
    t, why = glue_tile(cell, st.K)
    if t is None:
        bad(node, cell, (why))
        return
    L.extend(['noncomputable def U%d : MmGlue1.UTile := ⟨%d, %d, %d, %d, %d, %s, %d⟩' % (v, t['m1c'], t['m2c'], t['hq'], t['Tc'], t['dT'],
              ', '.join('⟨%d, %d⟩' % tuple(t[f]) for f in ('u', 'g1', 'g2', 'gT')), t['R']),
              'theorem S%d : SepAt (celU U%d) K%d [] := sepAt_down%s S%d A%d %s %s' % (v, v, st.kv, w2, st.v, st.kv, DK, DK)])
    y = special(C, st.K, t) if spc else None
    if spc and not y:
        bad(node, cell, ('four classes missing (%s) and no special tile fits' % sorted(miss)))
        return
    if y:
        if y['module'] not in MODS:
            MODS.append(y['module'])
        kn, X = 'MMExt.Kind.%s' % y['kind'], 'MMX.%s' % y['tag']
        bx = '(MMExt.infBox %s.BOX %s.PXL %s.TB)' % (X, X, X) if y['kind'] == 'inf' else '%s.BOX' % X
        L.extend(['/-- **leaf %d** (cell %s): no MM lead point in this glue tile; four classes come from the special tile `%s` -/' % (v, ' '.join(map(str, cell)), y['tag']),
                  'theorem closed%d : MmGlue1.UClosedU U%d := MMExt.S3X.closedU_of_sepX %s A%d S%d %s' % (v, v, kn, st.kv, v, DK),
                  '  (L := [MMExt.S3X.ofX %s ⟨MmGroup1.of8R %s %s.TILE, %s.MD⟩]) (fun x hx => by rw [List.mem_singleton.mp hx]; exact %s.BLK_ok)' % (kn, bx, X, X, X),
                  '  %s %s %s' % (DK, DK, DK), ''])
        LEAVES.append(dict(node=node, cell=list(cell), name='closed%d' % v, out=0, special=y['module'], tile={f: t[f] for f in ('m1c', 'm2c', 'hq', 'Tc', 'dT', 'u', 'g1', 'g2', 'gT', 'R')}, over=[x['name'] for x in st.K]))
        return
    e = end_block(C, st.K, t, miss) if out and len(grp) == 1 else None
    if e:
        if e['module'] not in MODS:
            MODS.append(e['module'])
        L.extend(['noncomputable def K%de : List Blk := [%s]' % (v, ', '.join(['TS%s' % z['name'] for z in st.K] + [e['blk']])),
                  'theorem A%de : ∀ x ∈ K%de, x.OK := allOK_add A%d %s' % (v, v, st.kv, e['ok']),
                  'theorem S%de : SepAt (celU U%d) K%de [] := sepAt_add (E := []) (F := []) S%d A%d %s %s %s' % (v, v, v, v, st.kv, e['ok'], DK, DK),
                  '/-- **leaf %d** (cell %s): no MM lead point in this glue tile; the END classes come from `%s` -/' % (v, ' '.join(map(str, cell)), e['module']),
                  'theorem closed%d : MmGlue1.UClosedU U%d := closedU_of_sep A%de S%de %s %s' % (v, v, v, v, DK, DK), ''])
        LEAVES.append(dict(node=node, cell=list(cell), name='closed%d' % v, out=0, end=e['module'], tile={f: t[f] for f in ('m1c', 'm2c', 'hq', 'Tc', 'dT', 'u', 'g1', 'g2', 'gT', 'R')}, over=[x['name'] for x in st.K]))
        return
    L.extend([
              '/-- **leaf %d** (cell %s): no MM lead point in this glue tile -/' % (v, ' '.join(map(str, cell))),
              'theorem closed%d : MmGlue1.UClosedU U%d := closedU_of_sep A%d S%d %s %s' % (v, v, st.kv, v, DK, DK) if not out else
              'theorem closed%d {R : List (List D3PTM.Gb1.Disc)} (hE : OutGroup U%d K%d R %d) : MmGlue1.UClosedU U%d := closedU_of_out A%d S%d %s hE %s %s' % (
                  v, v, st.kv, len(miss), v, st.kv, v, DK, DK, DK), ''])
    ROOM.append((cell, st.K, t)) if out else None
    LEAVES.append(dict(node=node, cell=list(cell), name='closed%d' % v, out=len(miss), miss=grp or [], tile={f: t[f] for f in ('m1c', 'm2c', 'hq', 'Tc', 'dT', 'u', 'g1', 'g2', 'gT', 'R')}, over=[x['name'] for x in st.K]))

def own_open(x):

    if x.get('pair') or x.get('sing') or x.get('grp'):
        return x['nosep']
    C = Cell((x['m1c'], x['m2c'], x['hq'], x['Tc'] - x['dT'], x['Tc'] + x['dT']))
    N0 = SF.own(C, x, x['nosep'], 'md' if PASS[0] == 1 else 'mv') if len(x['nosep']) > 12 else x['nosep']
    return [(p, q) for p, q in N0 if not ap_pair(C.reg(x, q), C.reg(x, p), x, q, x, p, wide=False)]

def push(T, i, cell, st):

    for y in T.TL[i]:
        if not y.get('moved'):
            st = push1(T, i, y, cell, st)
    return st

def push1(T, i, y, cell, st):
    tile_defs(T, i, y)
    C = Cell(cell)
    K, D = (st.K, st.D) if st else ([], [])
    WIDE[0] = False
    D1 = C.still(K, D)
    w1 = wd()
    WIDE[0] = False
    E, F = C.cross(K, y), C.own(K, y)
    w2 = wd()
    STAT['retest'] += len(D)
    STAT['pairs'] += len(y['labs']) * sum(len(z['labs']) for z in K)
    STAT['states'] += 1
    vis[0] += 1
    v = vis[0]
    K2 = K + [y]
    L.extend(['noncomputable def c%d : Cel := %s' % (v, cel_lean(C.c)), 'noncomputable def K%d : List Blk := [%s]' % (v, ', '.join('TS%s' % z['name'] for z in K2)),
              'theorem A%d : ∀ x ∈ K%d, x.OK := allOK_add %s TS%s_ok' % (v, v, 'A%d' % st.kv if st else 'allOK_nil', y['name'])])
    if st:
        L.append('theorem S%da : SepAt c%d K%d %s := sepAt_down%s S%d A%d %s %s' % (v, v, st.kv, lst(D1), w1, st.v, st.kv, DK, DK))
    else:
        L.append('theorem S%da : SepAt c%d [] [] := sepAt_nil _' % (v, v))
    L.extend(['theorem S%d : SepAt c%d K%d %s :=' % (v, v, v, lst(D1 + E + F)),
              '  sepAt_add%s (E := %s) (F := %s) S%da %s TS%s_ok %s %s' % (w2, lst(E), lst(F), v, 'A%d' % st.kv if st else 'allOK_nil', y['name'], DK, DK), ''])
    st = St(v, v, K2, D1 + E + F)
    return st

def labs(T, i):
    return {c for x in T.TL.get(i, []) for e in x['labs'] for c in e}

def full(T, i, acc):

    acc = acc | labs(T, i)
    ch = T.kids.get(i, [])
    return all(full(T, j, acc) for j in ch) if ch else acc >= LAY[0][0].end

def some(T, i, acc):
    acc = acc | labs(T, i)
    ch = T.kids.get(i, [])
    return any(some(T, j, acc) for j in ch) if ch else acc >= LAY[0][0].end

def walk_end(f, T, i, cell, st0, st, node, acc):

    cell = meet(cell, tuple(T.N[i]['cell']))
    if cell is None:
        return
    if full(T, i, acc):
        walk(f, T, i, cell, st, node)
        return
    if some(T, i, acc) and T.kids.get(i):
        if i in T.TL:
            st = push(T, i, cell, st)
            acc = acc | labs(T, i)
        for j in sorted(T.kids[i]):
            walk_end(f, T, j, cell, st0, st, node, acc)
        return
    down(f + 1, cell, st0, node)

def walk(f, T, i, cell, st, node):

    cell = meet(cell, tuple(T.N[i]['cell']))
    if cell is None:
        return
    if T.N[i].get('special'):

        HELD.append((T.N[i]['special'], cell))
        return
    if f == 0:
        node = '%s/%d' % (T.tag, i)
    for i_, y_ in T.AT.get(i, []):
        st = push1(T, i_, y_, cell, st)
    if i in T.TL:
        st = push(T, i, cell, st)
    ch = sorted(T.kids.get(i, []))
    if ch:
        for j in ch:
            walk(f, T, j, cell, st, node)
        return

    down(f + 1, cell, st, node)

def down(f, cell, st, node):
    if st is not None and sum(len(e) for x in st.K for e in x['labs']) >= a.all:
        f = len(LAY)
    while f < len(LAY):
        hit = [(T, r) for T in LAY[f] for r in sorted(T.kids.get(-1, [])) if meet(cell, tuple(T.N[r]['cell'])) is not None]
        if hit:

            iv = sorted((max(cell[3], T.N[r]['cell'][3]), min(cell[4], T.N[r]['cell'][4])) for T, r in hit)
            lo = cell[3]
            for p, q in iv:
                if p > lo:
                    leaf((cell[0], cell[1], cell[2], lo, p), st, 0, node)
                lo = max(lo, q)
            if lo < cell[4]:
                leaf((cell[0], cell[1], cell[2], lo, cell[4]), st, 0, node)
            for T, r in hit:
                walk_end(f, T, r, cell, st, st, node, set())
            return
        f += 1
    if st is None:
        bad(node, cell, 'no tile above')
    else:
        leaf(cell, st, 0, node)

sys.setrecursionlimit(20000)
for PASS[0] in (1, 2):
    for v in (L, LEAVES, BADL, MODS, ROOM, ENDWHY, HELD):
        v.clear()
    DONE.clear()
    vis[0] = 0
    STAT.update(pairs=0, retest=0, splits=0, states=0, wide=0, endcuts=0)
    for y in LAY:
        for T in y:
            for x in (z for q in T.TL.values() for z in q):
                if PASS[0] == 2:
                    x['mv'] = [[d for k, d in enumerate(md_) if k <= 1 or k in nd] for md_, nd in zip(x['md'], x['need'])]
                x['D0'] = own_open(x)
    for T in LAY[0]:
        for r in sorted(T.kids.get(-1, [])):
            walk(0, T, r, None, None, None)
T1 = LAY[0][0]
head = ['import MmGroup1.SepMixV1' if STAT['wide'] else 'import MmGroup1.SepV3'] + (['import MmGroup1.PairBlkV1'] if any(n.endswith('p') for n in DONE) else []) + (['import MmGroup1.SharpBlkV1'] if any(n[-1] in 'qt' for n in DONE) else []) + ['import %s' % m for m in sorted({x['blk'] for y in LAY for T in y for q in T.TL.values() for x in q if x['name'] in DONE and x.get('blk')} - {'MmGroup1.SharpBlkV1', 'MmMid2.BlkGV1', 'MmMid2.KillPV1'})] + (['import MmGroup1.SingBlkV2' if any(x.get('ok2') for y in LAY for T in y for q in T.TL.values() for x in q if x['name'] in DONE) else 'import MmGroup1.SingBlkV1'] if any(n.endswith('s') for n in DONE) else []) + (['import MmMid2.KillPV1' if any(T.su == 'SingOKG5' for y in LAY for T in y) else 'import MmMid2.BlkGV1'] if any(T.su.startswith('SingOKG') for y in LAY for T in y) else []) + (['import MMEXT.SepXV3'] if any(x.get('special') for x in LEAVES) else []) + ['import %s' % m for m in MODS] + [
    '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '',
    '/-! Separation tree of the root-following tiles %s (box %s, root %d): %d tiles, %d leaves (mmGroup1 mm_septree_v24.py). -/' % (
        ', '.join('`%s`' % T.tag for y in LAY for T in y), T1.box, T1.j, len(DONE), len(LEAVES)), '',
    'namespace MMS.%s' % a.outtag, '', 'open MmGroup1 MmGroup1.S3', 'open MmGroup1.S2 (Cel celU)', '', 'noncomputable section', '']
ax = ['#print axioms MMS.%s.%s' % (a.outtag, x['name']) for x in LEAVES]
os.makedirs(a.outdir, exist_ok=True)
txt = '\n'.join(head + L + ['end', '', 'end MMS.%s' % a.outtag, ''] + ax + [''])
open(os.path.join(a.outdir, 'MMS_%s.lean' % a.outtag), 'w').write(txt)
json.dump(dict(format='MMS_SEP_v4', out=sum(1 for x in LEAVES if x['out']), layers=[[dict(tag=T.tag) for T in y] for y in LAY], outtag=a.outtag, box=T1.box, j=T1.j, module='MMS_%s' % a.outtag, leaves=LEAVES,
               bad=[(n, list(c), w) for n, c, w in BADL], held=[(w, list(c)) for w, c in HELD], stat=STAT), open(os.path.join(a.outdir, 'MMS_%s.json' % a.outtag), 'w'))
print('SEPTREE %s: %d tiles used, %d classes, %d leaves closed (%d of them with the END classes from outside), %d leaves not; states %d, pairs %d, tests of open pairs %d, extra cuts %d, states with the test across charts %d; %d bytes; %.1f s' % (
    a.outtag, len(DONE), sum(len(e) for y in LAY for T in y for q in T.TL.values() for x in q if x['name'] in DONE for e in x['labs']), len(LEAVES), sum(1 for x in LEAVES if x['out']), len(BADL), STAT['states'], STAT['pairs'], STAT['retest'],
    STAT['splits'], STAT['wide'], len(txt), time.time() - t0))
print('SHARP: pairs %d, singles %d' % tuple(sum(len(x['labs']) for y in LAY for T in y for q in T.TL.values() for x in q if x['name'] in DONE and x['name'][-1] == k) for k in 'qt'))
print('PAIR TUBES %d, SINGLES %d;' % (sum(len(x['labs']) for y in LAY for T in y for q in T.TL.values() for x in q if x.get('pair') and x['name'] in DONE), sum(len(x['labs']) for y in LAY for T in y for q in T.TL.values() for x in q if x.get('sing') and x['name'] in DONE)), 'C DISCS for %d classes; pairs open inside tiles %d of %d' % (sum(1 for y in LAY for T in y for q in T.TL.values() for x in q if x['name'] in DONE for n in x['need'] if n),
    sum(len(x['D0']) for y in LAY for T in y for q in T.TL.values() for x in q if x['name'] in DONE), sum(len(x['nosep']) for y in LAY for T in y for q in T.TL.values() for x in q if x['name'] in DONE)))
print('END BLOCKS %d given, leaves closed with one: %d, cuts along their cells: %d' % (len(EBL), sum(1 for x in LEAVES if x.get('end')), STAT['endcuts'])) if EBL else None
print('SPECIAL TILES %d given, leaves closed with one: %d' % (len(SPL), sum(1 for x in LEAVES if x.get('special')))) if SPL else None
print('HELD BY SPECIAL TILES OR DISCS: %d cells without a leaf' % len(HELD)) if HELD else None
for w in ENDWHY[:8]:
    print(w)
for w in sorted(set(WHY))[:12]:
    print(w)
for n, c, w in BADL[:12]:
    print('OPEN %s cell %s: %s' % (n, ' '.join(map(str, c)), w))
print('%s %s' % ('SEP_OK' if not BADL else 'SEP_PART', a.outtag))
if a.endroom:

    for cell, K, g in ROOM:
        best = (9e9, None, None)
        for T_ in (cell[3] + (cell[4] - cell[3]) * f for f in (1e-9, 0.02, 0.1, 0.3, 0.6, 1.0)):
            for s1 in (-1, 0, 1):
                for s2 in (-1, 0, 1):
                    m1, m2, TT = (cell[0] + s1 * cell[2]) / Q30, (cell[1] + s2 * cell[2]) / Q30, T_ / Q30
                    m3 = 1 - m1 - m2
                    ap_ = complex(*g['u']) + complex(*g['g1']) * (m1 - g['m1c'] / Q30) + complex(*g['g2']) * (m2 - g['m2c'] / Q30) + complex(*g['gT']) * (TT - g['Tc'] / Q30)
                    u = min(GL.roots_at(m1, m2, TT), key=lambda r: abs(r - ap_ / Q30))
                    z = (TT - 1j) / (TT + 1j)
                    w = -(m1 / z + m2 * u) / m3
                    for x in K:
                        b = ((m1 * Q30 - x['m1c']) / x['hq'], (m2 * Q30 - x['m2c']) / x['hq'], (T_ - x['Tc']) / x['dT'])
                        for e, d5 in zip(x['labs'], x['md']):
                            gp = []
                            for k, tar in ((0, -u), (1, -w)):
                                _, c0, c1, c2, c3, _, _, _, r = d5[k]
                                v = complex(*c0) + complex(*c1) * b[0] + complex(*c2) * b[1] + complex(*c3) * b[2]
                                gp.append((abs(v / 2 ** 60 - tar) - r / 2 ** 60) / abs(tar))
                            if max(gp) < best[0]:
                                best = (max(gp), e, (round(TT, 5), round(abs(u), 3), round(abs(w), 3), [round(q, 4) for q in gp]))
        print('END ROOM cell %s T %.4f..%.4f: nearest other class %s, relative distance %.4f of (x, y) from (-u2, -u3), at T, |u2|, |u3|, (x, y) = %s' % (cell[:3], cell[3] / Q30, cell[4] / Q30, best[1], best[0], best[2]))
