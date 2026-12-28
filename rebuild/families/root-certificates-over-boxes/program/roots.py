#!/usr/bin/env python3
"""roots.py: certificates that ONE root of the mixed quartic lies in a given rectangle for every point of a box (statement HexProp B Rb of
the Lean file DblQS.RootSideV1).

One certificate with one unknown a leaf, of the program DblQS.RowsR1V1.prog (lib/rowsR1_prog_v1.json): the root nearest the hint at the
centre of the box is the start, u = xbar + dl y, seed 1 / (Q'(u) dl), a Newton iteration in whole numbers, then the enclosure of y.

A task is one JSON line: "id", "B" (box, whole numbers), "Rb" (rectangle, whole numbers), "hint" = [re, im].  A box whose enclosure does
not fit is halved along the axis with the largest motion of the root, up to QS_ADAPT times.  With QS_LEAN=1 the program writes Lean
modules QS_SRC/QS_NS/RUN/M<QS_MBASE + n>.lean, each closed when it holds QS_PER_MOD leaves: hex_<leaf> a leaf, and for a halved box the
cover and one theorem for the whole box.
usage: roots.py TASKS.jsonl OUT.jsonl RUN
"""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import json  # noqa: E402
import sys  # noqa: E402
import time  # noqa: E402

import numpy as np  # noqa: E402

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pairs as Q2  # noqa: E402  (twin imports + shared helpers; its main() is guarded)

T, C, E, F = Q2.T, Q2.C, Q2.E, Q2.F
OFF, ONE = Q2.OFF, Q2.ONE
RR = os.path.join(Q2.LIB, 'rowsR1_prog_v1.json')
lit, lean_name, ct_lean, pm_json, cdiv = Q2.lit, Q2.lean_name, Q2.ct_lean, Q2.pm_json, Q2.cdiv


def root_near(p, ref):
    r = np.roots(Q2.coeffs(*p))
    k = int(np.argmin(np.abs(r - ref)))
    return r[k], [r[i] for i in range(4) if i != k]


def samples(B, hint):
    lo, hi = Q2.real_box(B)
    cen = [(lo[a] + hi[a]) / 2 for a in range(3)]
    r0, oth0 = root_near(cen, hint)
    out = [(cen, r0, oth0)]
    for i in range(3):
        for j in range(3):
            for k in range(3):
                p = [lo[0] + (hi[0] - lo[0]) * i / 2, lo[1] + (hi[1] - lo[1]) * j / 2, lo[2] + (hi[2] - lo[2]) * k / 2]
                r, oth = root_near(p, r0)
                out.append((p, r, oth))
    return out


def split_axis1(B, hint):
    lo, hi = Q2.real_box(B)
    cen = [(lo[a] + hi[a]) / 2 for a in range(3)]
    r0, _ = root_near(cen, hint)
    best, ba = -1.0, 0
    for a in range(3):
        mv = 0.0
        for v in (lo[a], hi[a]):
            p = list(cen)
            p[a] = v
            mv = max(mv, abs(root_near(p, r0)[0] - r0))
        if mv > best:
            best, ba = mv, a
    return ba


def one_cert1(prog, pout, cfg, W, pc6, h6, y0, Y0):
    cd, yd, gR, gM = cfg
    Ks = Q2.kits(W, max(cfg))
    xs = [(int(round(y0.real * ONE)), int(round(y0.imag * ONE)))]
    ysq = [[(Q2.rnd20(Y0.real), Q2.rnd20(Y0.imag))]]
    X, Y = C.newton(Ks, 6, 1, cd, yd, pc6, h6, xs, ysq, prog, pout)
    ok, worst, A, Bm = C.checkCore(Ks[gR], Ks[gM], Ks[cd], Ks[yd], 6, 1, prog, pout, pc6, h6, [1], [1], X, Y, detail=True)
    rR, rI = [max(1, 3 * A[0])], [max(1, 3 * A[1])]
    ok, worst, A, Bm = C.checkCore(Ks[gR], Ks[gM], Ks[cd], Ks[yd], 6, 1, prog, pout, pc6, h6, rR, rI, X, Y, detail=True)
    if not ok and worst < 8:
        rad = rR + rI
        for _ in range(8):
            imgv = [A[i] + sum(Bm[i][j] * rad[j] for j in range(2)) // ONE + 1 for i in range(2)]
            rad = [max(1, (5 * v) // 4) for v in imgv]
            if max(rad) > 1 << 400:   # the iteration for the radii diverges
                ok = False
                break
            try:
                ok, worst, A, Bm = C.checkCore(Ks[gR], Ks[gM], Ks[cd], Ks[yd], 6, 1, prog, pout, pc6, h6, rad[:1], rad[1:], X, Y,
                                               detail=True)
            except (OverflowError, ZeroDivisionError):
                ok = False
                break
            if ok:
                rR, rI = rad[:1], rad[1:]
                break
    if not ok:
        return dict(ok=False, worst=float(worst))
    okE, worstE, _, _, envM = E.checkE(Ks[gR], Ks[gM], Ks[cd], Ks[yd], 6, 1, prog, pout, pc6, h6, rR, rI, X, Y, detail=True)
    if not okE:
        return dict(ok=False, worst=float(worstE), reason='checkE twin fails after checkCore pass')
    KM = Ks[gM]
    HD = F.hull_data(KM, C.getD(envM, 6, T.czero))
    assert F.hullB(KM, C.getD(envM, 6, T.czero), HD) and HD[2] == 64
    return dict(ok=True, worst=float(worstE), X=X, Y=Y, rR=rR, rI=rI, HD=HD)


def rect1(HD, xbn, xbin, dln):
    a, b, _, r, s = HD
    X2 = ONE
    nums = (2 * xbn * X2 + dln * (2 * a - 2 * r), 2 * xbn * X2 + dln * (2 * a + 2 * r), 2 * xbin * X2 + dln * (2 * b - 2 * s),
            2 * xbin * X2 + dln * (2 * b + 2 * s))
    tight = [OFF + nums[0] // (2 * X2), OFF + cdiv(nums[1], 2 * X2), OFF + nums[2] // (2 * X2), OFF + cdiv(nums[3], 2 * X2)]
    return nums, tight


def rect1_ok(Rb, nums, dln):
    X2 = ONE
    return (dln > 0 and 2 * (Rb[0] - OFF) * X2 <= nums[0] and nums[1] <= 2 * (Rb[1] - OFF) * X2 and 2 * (Rb[2] - OFF) * X2 <= nums[2] and
            nums[3] <= 2 * (Rb[3] - OFF) * X2)


class GenR:
    def __init__(self):
        self.cfg = tuple(int(v) for v in os.environ.get('QS_CFG', '5,2,9,5').split(','))
        self.W = int(os.environ.get('QS_W', '160'))
        self.dlfs = [float(v) for v in os.environ.get('QS_DLF', '1.0').split(',')]
        self.adapt = int(os.environ.get('QS_ADAPT', '6'))
        d = json.load(open(RR))
        assert d['k'] == 6 and d['n'] == 1 and d['out'] == [36] and d['lean_module'] == 'DblQS.RowsR1V1'
        self.prog, self.pout = [tuple(x) for x in d['ins']], d['out']

    def leaf(self, B, hint, Rb):
        t0 = time.time()
        pc3, h3 = Q2.pc_h_of_B(B)
        assert Q2.boxok(pc3, h3) and Q2.leB(B, pc3, h3)
        sm = samples(B, hint)
        cen, r0, oth0 = sm[0]
        xbr, xbi = Q2.q60(r0.real), Q2.q60(r0.imag)
        xbar = complex(xbr, xbi) / ONE
        motion = max(abs(r - xbar) for _, r, _ in sm)
        gap = min(abs(r - w) for _, r, oth in sm for w in oth)
        A = Q2.coeffs(*cen)
        best, tries = None, []
        for dlf in self.dlfs:
            dl = Q2.q60(max(dlf * motion, 2.0 ** -30))
            dlv = dl / ONE
            # Newton polish of the root on the centre quartic (numpy root is already accurate), seed y0, preconditioner 1 / (Q' dl)
            u = r0
            for _ in range(3):
                u = u - np.polyval(A, u) / np.polyval(np.polyder(A), u)
            y0 = (u - xbar) / dlv
            Y0 = 1.0 / (np.polyval(np.polyder(A), u) * dlv)
            pc6, h6 = pc3 + [xbr, xbi, dl], h3 + [0, 0, 0]
            r = one_cert1(self.prog, self.pout, self.cfg, self.W, pc6, h6, y0, Y0)
            tr = dict(dlf=dlf, ok=r['ok'], worst=r['worst'])
            if r['ok']:
                nums, tg = rect1(r['HD'], xbr, xbi, dl)
                inside = rect1_ok(Rb, nums, dl)
                area = (tg[1] - tg[0]) * (tg[3] - tg[2]) / ONE ** 2
                tr.update(tight=[(v - OFF) / ONE for v in tg], inside=inside)
                if best is None or (inside, -area) > (best[0], -best[1]):
                    best = (inside, area, dlf, dl, pc6, h6, r, tg)
            tries.append(tr)
        rec = dict(motion=motion, gap=gap, xbar=[xbar.real, xbar.imag], tries=tries, twin_s=round(time.time() - t0, 2))
        if best is None:
            rec.update(ok=False, reason='no passing cert')
            return rec
        inside, area, dlf, dl, pc6, h6, r, tg = best
        rec.update(ok=inside, reason='' if inside else 'root rectangle not inside Rb', dlf=dlf, pc=pc6, h=h6, rR=r['rR'], rI=r['rI'],
                   worst=r['worst'], HD=list(r['HD']), tight=tg, tight_real=[(v - OFF) / ONE for v in tg], Rb=list(Rb), _X=r['X'],
                   _Y=r['Y'])
        return rec

    def tile(self, B, hint, Rb, path, depth, out):
        rec = self.leaf(B, hint, Rb)
        rec['B'], rec['path'] = list(B), path
        if rec['ok'] or depth >= self.adapt:
            out.append(rec)
            return ('leaf', rec)
        a = split_axis1(B, hint)
        lo_half, hi_half = Q2.halves(B, a)
        m = lo_half[2 * a + 1]
        tl = self.tile(lo_half, hint, Rb, path + 'xyz'[a] + 'l', depth + 1, out)
        th = self.tile(hi_half, hint, Rb, path + 'xyz'[a] + 'h', depth + 1, out)
        return ('node', a, m, tl, th)


def leaf_block(j, rec, X, Y, rbn):
    cd, yd, gR, gM = rec['cfg']
    args = 'K%d K%d K%d K%d K%d_lok K%d_lok' % (gR, gM, cd, yd, gR, gM)
    hd, t = rec['HD'], 't%d_' % j
    return ['-- root tile %s leaf %s: worst %.4f, tight root box [%.5f, %.5f] x [%.5f, %.5f]' % ((rec['id'], rec['path'] or '-',
                                                                                             rec['worst']) + tuple(rec['tight_real'])),
            'def %sB : M1LA.IBox := ⟨%s⟩' % (t, ', '.join(map(str, rec['B']))),
            'def %spc : List Int := [%s]' % (t, ', '.join(map(lit, rec['pc']))),
            'def %sh : List Int := [%s]' % (t, ', '.join(map(lit, rec['h']))),
            'def %srR : List Nat := [%s]' % (t, ', '.join(map(str, rec['rR']))),
            'def %srI : List Nat := [%s]' % (t, ', '.join(map(str, rec['rI']))),
            'def %sX : List CT := [%s]' % (t, ', '.join(ct_lean(z) for z in X)),
            'def %sY : List (List CT) := [%s]' % (t, ', '.join('[' + ', '.join(ct_lean(z) for z in row) + ']' for row in Y)),
            'set_option maxHeartbeats 0 in',
            'theorem %sck : checkE %s 6 1 DblQS.RowsR1V1.prog DblQS.RowsR1V1.out %spc %sh %srR %srI %sX %sY = true := by decide +kernel'
            % (t, args, t, t, t, t, t, t),
            'set_option maxHeartbeats 0 in',
            '/-- root existence for tile %s leaf %s -/' % (rec['id'], rec['path'] or '-'),
            'theorem hex_%s : DblQS.RootSideV1.HexProp %sB %s :=' % (lean_name(rec['leaf']), t, rbn),
            ('  DblQS.RootSideV1.rootExists_of_rowsR1 %s rfl rfl rfl DblQS.RootSideV1.hpR %spc %sh %srR %srI %sX %sY rfl rfl rfl rfl '
             '%sck %sB %s') % (args, t, t, t, t, t, t, t, t, rbn),
            '    (by decide +kernel) (by decide +kernel) ⟨rfl, rfl, rfl⟩ %s %s %d %d (by decide +kernel) (by decide +kernel)' % (
                lit(hd[0]), lit(hd[1]), hd[3], hd[4]), '']


def tree_lean(tr, lj):
    if tr[0] == 'leaf':
        return '(.leaf t%d_B)' % lj[id(tr[1])]
    return '(.node %d %d %s %s)' % (tr[1], tr[2], tree_lean(tr[3], lj), tree_lean(tr[4], lj))


def tree_proof(tr):
    if tr[0] == 'leaf':
        return '(DblQS.RootSideV1.hex_mono (by decide +kernel) hex_%s)' % lean_name(tr[1]['leaf'])
    return '(DblQS.RootSideV1.hex_split %d %d %s %s)' % (tr[1], tr[2], tree_proof(tr[3]), tree_proof(tr[4]))


def batch_module(src, ns, run, name, tiles):
    mod = '%s.%s.%s' % (ns, run, name)
    km, kn = Q2.KITMOD[tiles[0]['leaves'][0][0]['W']]
    nl = sum(len(t['leaves']) for t in tiles)
    L = ['import DblQS.RootSideV1', 'import %s' % km, '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '',
         '/-! generated by dblQC1 py/dbl_rside_gen_v1.py: root EXISTENCE (DblQS.RootSideV1.HexProp B Rb: every census point of B has a '
         'root of the mix1 quartic in Rb) for %d per-root census tiles (%d leaves), each leaf from one one-unknown certificate of '
         'DblQS.RowsR1V1.prog (DblQS.RootSideV1.rootExists_of_rowsR1), theorem hex_<leaf id>; a split tile also gets cover_<tile id> '
         '(DblQS.CoverV1.coverB) and hex_<tile id> for the whole tile (hex_split / hex_mono) -/' % (len(tiles), nl), '',
         'namespace %s' % mod, '', 'open MixTM5 MixTMC6 MixTMS %s' % kn, '', 'noncomputable section', '']
    j, names = 0, []
    for k, t in enumerate(tiles):
        rbn = 'p%d_Rb' % k
        L += ['-- per-root census tile %s: %d leaf / leaves' % (t['id'], len(t['leaves'])),
              'def %s : M1LA.IR := ⟨%s⟩' % (rbn, ', '.join(map(str, t['Rb'])))]
        lj = {}
        for rec, X, Y in t['leaves']:
            lj[id(rec)] = j
            L += leaf_block(j, rec, X, Y, rbn)
            names.append('hex_' + lean_name(rec['leaf']))
            j += 1
        if len(t['leaves']) > 1:
            L += ['def p%d_B : M1LA.IBox := ⟨%s⟩' % (k, ', '.join(map(str, t['B']))),
                  'set_option maxHeartbeats 0 in',
                  'theorem cover_%s : DblQS.CoverV1.coverB %s p%d_B = true := by decide +kernel' % (lean_name(t['id']), tree_lean(t['tree'], lj), k),
                  'set_option maxHeartbeats 0 in',
                  '/-- **root existence for census tile %s** (whole box, from its %d leaves) -/' % (t['id'], len(t['leaves'])),
                  'theorem hex_%s : DblQS.RootSideV1.HexProp p%d_B %s :=' % (lean_name(t['id']), k, rbn),
                  '  ' + tree_proof(t['tree']), '']
            names += ['cover_' + lean_name(t['id']), 'hex_' + lean_name(t['id'])]
    L += ['end', '', 'end %s' % mod, '']
    L += ['#print axioms %s.%s' % (mod, n) for n in names]
    p = os.path.join(src, ns, run, name + '.lean')
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'x') as f:
        f.write('\n'.join(L) + '\n')
    return mod


def from_census(cfile, tfile):
    n = 0
    with open(tfile, 'x') as fo:
        for line in open(cfile):
            r = json.loads(line)
            if r.get('kind') != 'PERROOT':
                continue
            for tag, key, k in (('a', 'Rb_a', 0), ('b', 'Rb_b', 1)):
                fo.write(json.dumps(dict(id=r['id'].replace('-', 'm') + '_' + tag, B=r['B'], Rb=r[key], hint=r['roots_centre'][k],
                                         src='census PERROOT ' + r['id'])) + '\n')
                n += 1
    print('tasks', n)


def main():
    if sys.argv[1] == '--from-census':
        from_census(sys.argv[2], sys.argv[3])
        return
    tfile, outp = sys.argv[1], sys.argv[2]
    run = sys.argv[3] if len(sys.argv) > 3 else 'R0'
    lean = os.environ.get('QS_LEAN', '') == '1'
    src = os.environ.get('QS_SRC', 'src')
    ns = os.environ.get('QS_NS', 'DblQS')
    per = int(os.environ.get('QS_PER_MOD', '100'))
    mbase = int(os.environ.get('QS_MBASE', '0'))
    G = GenR()
    fo = open(outp, 'x')
    fm = open(outp + '.manifest.tsv', 'x') if lean else None
    mods, batch = [], []

    def flush():
        if not batch:
            return
        mod = batch_module(src, ns, run, 'M%04d' % (mbase + len(mods)), batch)
        mods.append(mod)
        for t in batch:
            for rec, _, _ in t['leaves']:
                fm.write('\t'.join(['leaf', rec['leaf'], t['id'], mod, '%s.hex_%s' % (mod, lean_name(rec['leaf'])),
                                    ','.join(map(str, rec['B'])), ','.join(map(str, t['Rb']))]) + '\n')
            if len(t['leaves']) > 1:
                fm.write('\t'.join(['tile', t['id'], t['id'], mod, '%s.hex_%s' % (mod, lean_name(t['id'])), ','.join(map(str, t['B'])),
                                    ','.join(map(str, t['Rb']))]) + '\n')
                fm.write('\t'.join(['cover', t['id'], t['id'], mod, '%s.cover_%s' % (mod, lean_name(t['id'])),
                                    ','.join(map(str, t['B'])), '']) + '\n')
        fm.flush()
        batch.clear()

    for ti, line in enumerate(open(tfile)):
        line = line.strip()
        if not line or line.startswith('#'):
            continue
        t = json.loads(line)
        B0 = [int(v) for v in t['B']]
        Rb = [int(v) for v in t['Rb']]
        hint = complex(*t['hint'])
        leaves = []
        tree = G.tile(B0, hint, Rb, '', 0, leaves)
        items = []
        for rec in leaves:
            rec.update(id=t['id'], idx=int(t.get('idx', ti)), cfg=list(G.cfg), W=G.W,
                       leaf=t['id'] + (('_' + rec['path']) if rec['path'] else ''))
            X, Y = rec.pop('_X', None), rec.pop('_Y', None)
            if rec['ok']:
                rec['X'] = [[pm_json(z[0]), pm_json(z[1])] for z in X]
                rec['Y'] = [[[pm_json(z[0]), pm_json(z[1])] for z in row] for row in Y]
                items.append((rec, X, Y))
            fo.write(json.dumps(rec) + '\n')
            fo.flush()
        complete = len(items) == len(leaves)
        if lean and items:
            if complete:
                batch.append(dict(id=t['id'], B=B0, Rb=Rb, leaves=items, tree=tree))
            else:
                for it in items:
                    batch.append(dict(id=it[0]['leaf'], B=it[0]['B'], Rb=Rb, leaves=[it], tree=('leaf', it[0])))
            if sum(len(b['leaves']) for b in batch) >= per:
                flush()
        print('%s: %d leaves, %d ok%s, twin %.1f s; tight %s' % (
            t['id'], len(leaves), len(items), '' if complete else ' (INCOMPLETE)', sum(r['twin_s'] for r in leaves),
            ' '.join('[%.4f,%.4f]x[%.4f,%.4f]' % tuple(r['tight_real']) for r in leaves if r['ok'])[:300]), flush=True)
    if lean:
        flush()
        fm.close()
        with open(outp + '.mods', 'x') as f:
            f.write(''.join(m + '\n' for m in mods))
    fo.close()


if __name__ == '__main__':
    main()
