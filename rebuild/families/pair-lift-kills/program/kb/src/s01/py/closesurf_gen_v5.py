#!/usr/bin/env python3
""
import json
import os
import sys
import time

sys.path.insert(0, '@KIT@/kb/src/s22/py')
sys.path.insert(0, '@KIT@/kb/src/s26/py')
sys.path.insert(0, '@KIT@/kb/src/s38/py')
import mpmath as mp  # noqa: E402
import stage2_tree_v4 as TV  # noqa: E402
import pilot_exact_v5 as X5  # noqa: E402
import pilot_exact_v5md as X5MD  # noqa: E402
import restr_aff_twin_v1 as RA  # noqa: E402

K, O, C, F = X5.K, X5.O, X5.C, X5.F
TZM_FILE = '@KIT@/kb/src/s36/mono/tzm/tztailm_v1.json'
TZM = json.load(open(TZM_FILE))
PINT = X5MD.PINT
DBSLOT = 534
assert TZM['last'] == 253 and TZM['steps'][0]['slot'] == 94, 'tzStepsM layout'
assert PINT['steps'][0]['slot'] == 254 and PINT['last'] == 533, 'V3m layout'
assert X5MD.DBSTEP['slot'] == DBSLOT
_k3, _m3 = X5.KC.compile_prog(TZM['steps'] + PINT['steps'] + [X5MD.DBSTEP], 94)
PROG3 = [tuple(x) for x in _k3]
R3 = {sl: _m3[sl] for sl in _m3}
GEN_TZ = [7, 15]
GEN_PIN = [23, 31, 39, 47]
TZ_FORMS = {li: TZM['atoms'][li] for li in GEN_TZ}
assert TZ_FORMS[7] == [[670], [671]] and TZ_FORMS[15] == [[798], [799]], TZ_FORMS
PIN_FORMS = {}
for _ci, _cs in enumerate(PINT['cases']):
    if _cs['label'] in GEN_PIN:
        PIN_FORMS[_cs['label']] = PINT['atoms'][_ci]
assert sorted(PIN_FORMS) == GEN_PIN
DB_ATOMS = [4 * DBSLOT + 2, 4 * DBSLOT + 3]
SLOTS = sorted({a // 4 for f in list(TZ_FORMS.values()) + list(PIN_FORMS.values()) for cl in f for a in cl} | {DBSLOT})


def run_parent(rec, lift):
    """the parent chain (pilot_exact_v5md.run_box_t with the tzStepsM tail); returns chain data + stage-3 registers"""
    t0 = time.process_time()
    chart = rec.get('chart', 'factored_mix1').split('_')[0]
    pc, h = [int(v) for v in rec['box']['pc']], [int(v) for v in rec['box']['h']]
    x0 = [tuple(int(u) for u in v) for v in rec['seed']['x0']]
    y0 = [[tuple(int(u) for u in w) for w in row] for row in rec['seed']['Y0']]
    rR, rI = [int(v) for v in rec['radii']['rR']], [int(v) for v in rec['radii']['rI']]
    rprog, rout = X5.rows(chart)
    X, Y = C.newton(X5.Ks, 3, 6, 8, 4, pc, h, x0, y0, rprog, rout)
    env = X5.E.envMof(X5.Ks[12], X5.Ks[7], 6, pc, h, rR, rI, X5.E.xR(X5.Ks[12], X5.Ks[8], X))
    envp = [mp.mpf(pc[0]) / 2 ** 64, mp.mpf(pc[1]) / 2 ** 64, mp.mpf(pc[2]) / 2 ** 64] + \
        [mp.mpc(mp.mpf(u_[0]) / 2 ** 64, mp.mpf(u_[1]) / 2 ** 64) for u_ in x0]
    FR0, outs0, _ = X5.front(chart, lift, 0, 0, mirror=True)
    V0 = X5.front_point(FR0, envp)
    ref = {i: V0[outs0[i]] for i in range(24)}
    X5.EL.run_pt(X5.R5B, ref)
    g = X5.GR.grade_lean(X5.R5B, 24, ref, ties=[(91, 94)])
    ex = g['ex']
    kk, km, kc, win = X5MD.choose_kk_kc_s(ref, ex, lambda kk_: 3 * (ex[86] + kk_) + 3 * ex[91] - 4 * ex[54])
    kins2, regof2 = X5.KC.compile_prog(g['gsteps'], 24)
    FR, outs2, fM = X5.front(chart, lift, km, kc, mirror=True)
    regs1, f1, ff1 = X5.run_kins(env, FR)
    hdm = F.hull_data(K, C.tget(O, regs1, fM))
    offM = abs(hdm[0]) > hdm[3]
    env2 = [C.tget(O, regs1, r) for r in outs2]
    regs2, f2, ff2 = X5.run_kins(env2, [tuple(x) for x in kins2])
    kmul, _, _ = X5.run_kins([C.tget(O, regs2, regof2[86])], [('v', 0), ('d', 1 << (80 + kk), 0, 80), ('m', 0, 1)])
    env3 = [C.tget(O, regs2, regof2[2])] * 94
    for sl, src in ((2, 2), (8, 8), (9, 15), (10, 16), (11, 20), (12, 12), (50, 50), (54, 54), (91, 91), (92, 94)):
        env3[sl] = C.tget(O, regs2, regof2[src] if src >= 24 else src)
    env3[86] = C.tget(O, kmul, 2)
    regs3, f3, ff3 = X5.run_kins(env3, PROG3)
    kgc, _, _, _ = X5.hull(regs2, regof2[86])
    _, e86 = X5.unpack(C.tget(O, regs2, regof2[86])[0])
    rem86 = (e86 / X5.SCF) / abs(kgc) if kgc != 0 else float('inf')
    out = dict(chart=chart, lift=lift, ex86=ex[86], ex91=ex[91], ex54=ex[54], ex50=ex.get(50), ex94=ex.get(94), kk=kk, km=km,
               kc=kc, kc_window=win, flags=[f1, f2, f3], first_fail=[ff1, ff2, ff3], offM=offM, rem86_rel=rem86,
               exlist=g['exlist'], shs=g['shs'], fM=fM, outs2=outs2,
               hs1=[hd_row(C.tget(O, regs1, fM), fM), hd_row(C.tget(O, regs1, 3), 3)] +
               [hd_row(C.tget(O, regs1, i_), i_) for i_, t_ in enumerate(FR) if tuple(t_) == ('m', 0, 3)],
               t_chain=round(time.process_time() - t0, 2))
    return out, regs3


def hd_row(z, reg):
    hh = F.hull_data(K, z)
    return [reg, hh[0], hh[1], hh[2], hh[3], hh[4]]


def kaff(key):
    """per-axis (k, i) -> envRestrAff3 data (cn, 1, k); unsplit axis (0, 1, 0)"""
    return [[2 * i + 1 - (1 << k), 1, k] for (k, i) in key]


def key_of(sfx):
    ki = [[0, 0], [0, 0], [0, 0]]
    if sfx:
        for st in sfx.split(','):
            a, up = int(st[0]), st[1] == '+'
            ki[a][0] += 1
            ki[a][1] = 2 * ki[a][1] + (1 if up else 0)
    return tuple((k, i) for k, i in ki)


def restrict3(z, aff):
    for ax in range(3):
        cn, wn, k = aff[ax]
        z = RA.cresAff(K, ax, cn, wn, k, z)
    return z


class Node:
    def __init__(self, regs3, key):
        self.key = key
        self.aff = kaff(key)
        self.h = {}
        self.z = {}
        for sl in SLOTS:
            reg = R3[sl]
            z = restrict3(C.tget(O, regs3, reg), self.aff)
            self.z[sl] = z
            self.h[sl] = hd_row(z, reg)

    def atom(self, a):
        rh = self.h[a // 4]
        cr, ci, rr, ri = rh[1], rh[2], rh[4], rh[5]
        kind = a % 4
        c, r = (cr, rr) if kind < 2 else (ci, ri)
        return c - r > 0 if kind in (0, 2) else c + r < 0

    def dead(self):
        if self.atom(DB_ATOMS[0]):
            return '+'
        if self.atom(DB_ATOMS[1]):
            return '-'
        return None

    def clauses(self):
        cl_of, fail = {}, []
        for lab, f in list(TZ_FORMS.items()) + list(PIN_FORMS.items()):
            for j, cl in enumerate(f):
                if all(self.atom(a) for a in cl):
                    cl_of[lab] = j
                    break
            else:
                fail.append(lab)
        return cl_of, fail

    def split_axis(self):
        zr, zi = self.z[DBSLOT]
        cr, _ = X5.unpack(zr)
        ci, _ = X5.unpack(zi)
        c0 = complex(cr.get((0, 0, 0), 0), ci.get((0, 0, 0), 0))
        best, bax = -1.0, None
        for a in range(3):
            mono = tuple(1 if t == a else 0 for t in range(3))
            ca = complex(cr.get(mono, 0), ci.get(mono, 0))
            sc = abs((c0.conjugate() * ca).imag)
            if sc > best * (1 + 1e-12):
                best, bax = sc, a
        if c0 == 0 or best <= 0:
            bax = min(range(3), key=lambda a: self.key[a][0])
        return bax

    def leafrow(self, kind, extra):
        if kind == 'DEAD':
            sl_used = [DBSLOT]
        elif kind == 'PIN':
            used = set()
            for lab, j in extra['clause'].items():
                f = TZ_FORMS.get(int(lab)) or PIN_FORMS.get(int(lab))
                for a in f[j]:
                    used.add(a // 4)
            sl_used = sorted(used)
        else:
            sl_used = []
        row = dict(key=[list(x) for x in self.key], aff=self.aff, kind=kind, hslots=sl_used, hs3r=[self.h[sl] for sl in sl_used])
        row.update(extra)
        return row


def child_key(key, a, up):
    kk_ = [list(x) for x in key]
    kk_[a][0] += 1
    kk_[a][1] = 2 * kk_[a][1] + (1 if up else 0)
    return tuple(tuple(x) for x in kk_)


def build_tree2(regs3, key0, dmax, ncap):
    """recursive tree: returns (shape, leaves); shape = 'L' (leaf) or [axis, lo_shape, hi_shape]; leaves in lower-first order
    (= CSF1.SCover.leaves)"""
    leaves, cnt = [], {'nodes': 0, 'maxd': 0}

    def rec(key, d):
        nd = Node(regs3, key)
        cnt['nodes'] += 1
        cnt['maxd'] = max(cnt['maxd'], d)
        db = nd.dead()
        if db is not None:
            leaves.append(nd.leafrow('DEAD', dict(db=db, depth=d)))
            return 'L'
        cl_of, fail = nd.clauses()
        if not fail:
            leaves.append(nd.leafrow('PIN', dict(clause={str(k): v for k, v in cl_of.items()}, depth=d)))
            return 'L'
        if d >= dmax or cnt['nodes'] + 2 > ncap:
            leaves.append(nd.leafrow('UNRES', dict(fail=fail, depth=d)))
            return 'L'
        a = nd.split_axis()
        lo = rec(child_key(key, a, False), d + 1)
        hi = rec(child_key(key, a, True), d + 1)
        return [a, lo, hi]
    shape = rec(key0, 0)
    return shape, leaves, cnt['nodes'], cnt['maxd']


def counts(leaves):
    return {kd: sum(1 for x in leaves if x['kind'] == kd) for kd in ('DEAD', 'PIN', 'UNRES')}


def parent_chain(par, pp, lift):
    tp = time.process_time()
    nd = par.node([(int(s[0]), s[1] == '+') for s in pp.split(',')]) if pp else None
    t_s2 = time.process_time() - tp
    kl = (nd.get('kB') if lift == 'B' else nd.get('kA')) if nd else None
    prow = dict(type='parent', path=pp, parB=nd.get('parB') if nd else None, contB=nd.get('contB') if nd else None,
                kA=nd.get('kA') if nd else None, kB=nd.get('kB') if nd else None, t_s2=round(t_s2, 2))
    regs3 = None
    if nd and nd.get('parB') and nd.get('contB') and kl in (None, 'none') and 'record' in nd:
        info, regs3 = run_parent(nd['record'], lift)
        prow.update(info)
        prow['record_id'] = nd['record']['id']
        prow['record'] = nd['record']
        if not all(info['flags']):
            regs3 = None
    elif nd and kl not in (None, 'none'):
        prow['census_killed'] = kl
    return prow, regs3


def v2int(n):
    n, k = int(n), 0
    while n > 0 and n % 2 == 0:
        n //= 2
        k += 1
    return k


def capped_node(path, caps):
    """the deepest census node on the box path within the exact-halving caps: per axis the first min(depth, cap) steps (original
    order); the dropped steps (original order) are the tree root suffix below that node"""
    used, keep, drop = [0, 0, 0], [], []
    for st in path.split(','):
        a = int(st[0])
        if used[a] < caps[a]:
            used[a] += 1
            keep.append(st)
        else:
            drop.append(st)
    return ','.join(keep), ','.join(drop)


def main5():
    """v5 (production, resume-safe): input rows {rf, idx, lift, path, k}; boxes grouped by (record, lift, parent node); RECORDS are
    dealt to workers by crc32(rf:idx) % NW (all nodes of a record on one worker, contiguous; one Parent build per record); OUT is
    APPENDED and groups whose boxes are all already in OUT are skipped (resume after a spot preemption)."""
    import zlib
    bf, dq0, dq1, ds, dmax, ncap = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
    outf, wk, nw = sys.argv[7], int(sys.argv[8]), int(sys.argv[9])
    done = set()
    if os.path.exists(outf):
        for ln in open(outf):
            try:
                d = json.loads(ln)
            except ValueError:
                continue
            if d.get('type') == 'box':
                done.add((d.get('rf'), d.get('idx'), d.get('lift'), d.get('path')))
    groups = {}
    for ln in open(bf):
        if not ln.strip():
            continue
        r = json.loads(ln)
        if zlib.crc32(('%s:%s' % (r['rf'], r['idx'])).encode()) % nw != wk:
            continue
        st = r['path'].split(',')
        cnt, n = [0, 0, 0], 0
        while n < len(st) and cnt != [dq0, dq1, ds]:
            cnt[int(st[n][0])] += 1
            n += 1
        if cnt != [dq0, dq1, ds]:
            continue
        groups.setdefault((r['rf'], int(r['idx']), r['lift'], ','.join(st[:n])), []).append((r, ','.join(st[n:])))
    keys = sorted(groups)
    todo = [g for g in keys if not all((g[0], g[1], g[2], r['path']) in done for r, _ in groups[g])]
    t0 = time.process_time()
    print('worker %d / %d: %d groups (%d already done), %d boxes to do' % (wk, nw, len(keys), len(keys) - len(todo),
          sum(len(groups[g]) for g in todo)), flush=True)
    cur, par, caps = None, None, None
    with open(outf, 'a') as fo:
        for (rf, idx, lift, pp) in todo:
            if cur != (rf, idx):
                rec = json.loads(open(rf).read().splitlines()[1 + idx])
                par = TV.Parent(rec)
                caps = [v2int(x) for x in rec['box']['h']]
                cur = (rf, idx)
            items = [(r, s) for r, s in groups[(rf, idx, lift, pp)] if (rf, idx, lift, r['path']) not in done]
            tg = time.process_time()
            prow, regs3 = parent_chain(par, pp, lift)
            prow.update(rf=rf, idx=idx, n_boxes=len(items), level='parent')
            fo.write(json.dumps(prow) + '\n')
            for r, sfx in items:
                tb = time.process_time()
                out = dict(type='box', k=r.get('k'), rf=rf, idx=idx, path=r['path'], lift=lift, tries=[])
                best = None
                if regs3 is not None:
                    shape, leaves, nodes, maxd = build_tree2(regs3, key_of(sfx), dmax, ncap)
                    best = dict(level='parent', parent=pp, sfx0=sfx, shape=shape, leaves=leaves, counts=counts(leaves), nodes=nodes,
                                max_depth=maxd)
                    out['tries'].append(dict(level='parent', counts=best['counts'], nodes=nodes, max_depth=maxd))
                elif prow.get('census_killed'):
                    best = dict(level='parent', parent=pp, sfx0=sfx, shape='L', leaves=[], counts={'DEAD': 0, 'PIN': 0, 'UNRES': 0},
                                nodes=0, max_depth=0, census_killed=prow['census_killed'])
                if best is None or best['counts']['UNRES'] > 0:
                    bpath, bsfx = capped_node(r['path'], caps)
                    if bpath != pp:
                        brow, bregs = parent_chain(par, bpath, lift)
                        brow.update(rf=rf, idx=idx, level='box', n_boxes=1)
                        fo.write(json.dumps(brow) + '\n')
                        if bregs is not None:
                            shape, leaves, nodes, maxd = build_tree2(bregs, key_of(bsfx), dmax, ncap)
                            cand = dict(level='box', parent=bpath, sfx0=bsfx, shape=shape, leaves=leaves, counts=counts(leaves),
                                        nodes=nodes, max_depth=maxd)
                            out['tries'].append(dict(level='box', counts=cand['counts'], nodes=nodes, max_depth=maxd))
                            if best is None or cand['counts']['UNRES'] < best['counts']['UNRES'] or (
                                    cand['counts']['UNRES'] == best['counts']['UNRES'] and len(leaves) < len(best['leaves'])):
                                best = cand
                if best is None:
                    out.update(status='no_parent_chain', leaves=[])
                else:
                    out.update(status='ok', **best)
                out['cpu'] = round(time.process_time() - tb, 2)
                fo.write(json.dumps(out) + '\n')
            fo.flush()
            print(json.dumps(dict(node=pp, rf=rf[-40:], idx=idx, boxes=len(items), cpu=round(time.process_time() - tg, 1))), flush=True)
    print('ALLDONE %.1f s' % (time.process_time() - t0), flush=True)


if __name__ == '__main__':
    main5()
