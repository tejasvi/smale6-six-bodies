"""One whole box: tile_box finds the certificates, emit writes the files.
Each of the 120 classes of solutions has its own tree of cuts: where its certificate fails on the box, the box is halved for this class alone.
The tubes of a class are glued along the cuts, one tube around U serves the whole box, and the classes are told apart by the rectangles around all their tubes."""
import contextlib
import io
import json
import os
import subprocess
import sys
import time
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
os.environ.setdefault('MODE', 'U4')
import npa_lighttiler_v2 as LT
EM = LT.EM
FAM_OF = {}
for _f, _ks in LT.ONLY.items():
    for _k in _ks.split(','):
        FAM_OF[_k] = _f


def ql(x):
    x = Fr(x)
    return '(%d / %d : ℚ)' % (x.numerator, x.denominator) if x.denominator != 1 else '(%d : ℚ)' % x.numerator


def filt(src, keep, dst):
    S = json.load(open(src))
    S['seeds'] = [s for s in S['seeds'] if (s.get('key'), s.get('idx')) in keep]
    json.dump(S, open(dst, 'w'))
    return len(S['seeds'])


def dupcheck(path, tag):
    try:
        S = json.load(open(path))
    except Exception as e:
        print('DUPCHECK %s unreadable %s' % (tag, e), flush=True)
        return
    byk = {}
    for s in S.get('seeds', []):
        z = s.get('zeta')
        if not z:
            continue
        try:
            v = [complex(float(a), float(b)) for a, b in z]
        except Exception:
            continue
        byk.setdefault(s.get('key'), []).append((s.get('idx'), v))
    dmin, bad = None, []
    for k, L in byk.items():
        for i in range(len(L)):
            for j in range(i + 1, len(L)):
                d = max(abs(a - b) for a, b in zip(L[i][1], L[j][1]))
                if dmin is None or d < dmin:
                    dmin = d
                if d < 1e-6:
                    bad.append('%s:%s=%s' % (k, L[i][0], L[j][0]))
    print('DUPCHECK %s min %s bad %d %s' % (tag, '%.3e' % dmin if dmin is not None else '-', len(bad), ' '.join(bad[:8])), flush=True)


def recs_on(c, fam, walked, out):
    buf = io.StringIO()
    os.environ.pop('FAILFAST', None)
    with contextlib.redirect_stdout(buf):
        EM.mode_recs([LT.GX, walked] + [str(x) for x in c] + [fam, out])
    return [json.loads(l) for l in open(out) if l.strip()]


_KTR = {}


def kill_ok(rr):
    if os.environ.get('KILLAWARE') != '1':
        return True
    import npa_light_f2_v1 as LG
    if 'TR' not in _KTR:
        _KTR['TR'] = json.load(open(LT.GX))
    kd = _KTR['TR']['kinds'][rr['key']]
    try:
        DC = LG.cubic(rr, kd['rows'])
        first = rr['kill'] if rr.get('kill') in kd['kills'] else LG.menu_of(kd['kills'])[rr['kc']]
        kc, why = LG.light_kill(DC, kd['kills'], first, [])
    except Exception:
        return False
    return kc is not None


def tile_box(slot, tag, box, s0, out):
    maxleaf = int(os.environ.get('MAXLEAF', '16'))
    minlog = int(os.environ.get('MINLOG', '5'))
    steps = os.environ.get('WALKSTEPS', '16')
    REF = LT.REF
    wk = os.path.join(out, 'work')
    os.makedirs(wk, exist_ok=True)
    t0 = time.time()
    trees, count, leaves, cert, opn, axc = {}, {}, [], [], [], {}
    root = LT.name_of(box)
    stack = [(box, {f: s0 for f in 'ABE'}, None, True)]
    nrec = 0
    while stack:
        c, src, need, first = stack.pop()
        nm = LT.name_of(c)
        if need is not None:
            gone = set(tuple(x[:2]) for x in cert) | set(tuple(x[:2]) for x in opn)
            need = {k for k in need if k not in gone}
            if not need:
                continue
        tc = time.time()
        got, walked = {}, {}
        for fam in 'ABE':
            fneed = None if need is None else {k for k in need if FAM_OF[k[0]] == fam}
            if fneed is not None and not fneed:
                continue
            s_in = src[fam]
            if fneed is not None:
                s_in = os.path.join(wk, 'f_%s_%s.json' % (nm, fam))
                filt(src[fam], fneed, s_in)
            dst = os.path.join(wk, 'w_%s_%s.json' % (nm, fam))
            okw, msg = LT.walk(fam, c, s_in, dst, os.environ.get('WALKFIRST', '32') if first else steps)
            if not okw:
                print('WALKFAIL %s %s %s' % (nm, fam, msg), flush=True)
                dst = s_in
            walked[fam] = dst
            dupcheck(dst, '%s %s' % (nm, fam))
            for rr in recs_on(c, fam, dst, os.path.join(wk, 'rec_%s_%s.jsonl' % (nm, fam))):
                got[(rr['key'], rr['idx'])] = rr
                nrec += 1
        want = set(got) if need is None else set(need)
        bad = set()
        for k in sorted(want):
            rr = got.get(k)
            trees.setdefault(k, {})
            if rr is not None and rr.get('good') and kill_ok(rr):
                j = len(leaves)
                rr = dict(rr, part=[str(x) for x in c], cls=list(k))
                leaves.append(rr)
                trees[k][nm] = {'box': [str(x) for x in c], 'leaf': j}
                count[k] = count.get(k, 0) + 1
            else:
                bad.add(k)
        if bad:
            rel = [(c[2 * t + 1] - c[2 * t]) / REF[t] for t in range(3)]
            ax = max(range(3), key=lambda t: rel[t])
            h1, h2 = LT.halves(c, ax)
            go = set()
            for k in sorted(bad):
                if (c[2 * ax + 1] - c[2 * ax]) < REF[ax] / 2 ** minlog:
                    opn.append([k[0], k[1], nm])
                    trees.pop(k, None)
                    continue
                if k in [tuple(x[:2]) for x in cert] or k in [tuple(x[:2]) for x in opn]:
                    continue
                trees[k][nm] = {'box': [str(x) for x in c], 'ax': ax, 'v': str((c[2 * ax] + c[2 * ax + 1]) / 2), 'lo': LT.name_of(h1), 'hi': LT.name_of(h2)}
                go.add(k)
            axc[ax] = axc.get(ax, 0) + len(bad)
            for k in sorted(go):
                pend = sum(1 for (_, _, nd, _) in stack if nd is not None and k in nd) + 2
                if count.get(k, 0) + pend > maxleaf:
                    cert.append([k[0], k[1], nm])
                    go.discard(k)
            if go:
                stack.append((h2, walked, set(go), False))
                stack.append((h1, walked, set(go), False))
            print('NODE %s want %d good %d bad %d split ax %d go %d secs %.0f' % (nm, len(want), len(want) - len(bad), len(bad), ax, len(go), time.time() - tc), flush=True)
        else:
            print('NODE %s want %d all good secs %.0f' % (nm, len(want), time.time() - tc), flush=True)
    certk = set(tuple(x[:2]) for x in cert) | set(tuple(x[:2]) for x in opn)
    for k in certk:
        trees.pop(k, None)
    with open(os.path.join(out, 'leaves.jsonl'), 'w') as f:
        for rr in leaves:
            f.write(json.dumps(rr) + '\n')
    nleaf = {('%s:%s' % k): sum(1 for v in t.values() if 'leaf' in v) for k, t in trees.items()}
    hist = {}
    for v in nleaf.values():
        hist[v] = hist.get(v, 0) + 1
    W = {'box': [str(x) for x in box], 'slot': slot, 'tag': tag, 'root': root, 'classes': {('%s:%s' % k): t for k, t in trees.items()},
         'cert': cert, 'open': opn, 'nleaf': nleaf, 'hist': {str(k): v for k, v in sorted(hist.items())}, 'records_computed': nrec,
         'secs': round(time.time() - t0, 1), 'axcount': axc, 'tool': 'tile_box'}
    json.dump(W, open(os.path.join(out, 'wbox.json'), 'w'), indent=1)
    print('DONE classes %d leaves %d cert %d open %d hist %s records %d secs %.0f' % (len(trees), sum(nleaf.values()), len(cert), len(opn), W['hist'], nrec,
                                                                                    time.time() - t0), flush=True)
    return W


def class_tree_leaves(t, nm):
    nd = t[nm]
    if 'leaf' in nd:
        return [nd['leaf']]
    return class_tree_leaves(t, nd['lo']) + class_tree_leaves(t, nd['hi'])


def abs2R(R, c):
    rl, rh, il, ih = R[c]
    return max(rl, -rh, 0) ** 2 + max(il, -ih, 0) ** 2, max(rl * rl, rh * rh) + max(il * il, ih * ih)


def pairM2(RA, RB, a, b, TT, TA):
    same = a == b
    comm = (lambda c: EM.F2.cmF(EM.CFG, a, b, c))
    if any((same or comm(c)) and EM.sepC(RA, RB, c, False) for c in range(7)) and any((same or comm(c)) and EM.sepC(RA, RB, c, EM.SG[c]) for c in range(7)):
        return "comm" if not same else "same"
    t = TT.get((a, b))
    if t is not None:
        c, c2, ln, ld, rev = t
        if ln >= 0 and ld > 0:
            A2, B2 = abs2R(RA, c), abs2R(RB, c2)
            if (ln * ln * B2[1] < ld * ld * A2[0]) if rev else (ln * ln * A2[1] < ld * ld * B2[0]):
                return "mag2"
    u = TA.get((a, b))
    if u is not None:
        c, c2, kap = u
        if EM.maxabsR(RA, c) + EM.maxabsR(RB, c2) < kap:
            return "add"
    return None


def pairM3(RA, RB, a, b, TT, TA, S):
    m = pairM2(RA, RB, a, b, TT, TA)
    if m is not None:
        return m
    return "scale" if S.ok(RA, RB, a, b) else None


def emit(a):
    sys.set_int_max_str_digits(0)
    import npa_light_f2_v1 as LG
    import npa_u4s6_v1n as U4S
    out, mod, srcdir = os.path.abspath(a[0]), a[1], os.path.abspath(a[2])
    rmin = float(a[3]) if len(a) > 3 else 0.004
    batch = int(a[4]) if len(a) > 4 else 24
    W = json.load(open(os.path.join(out, 'wbox.json')))
    L = [json.loads(l) for l in open(os.path.join(out, 'leaves.jsonl')) if l.strip()]
    rep = {'mod': mod, 'box': W['box'], 'version': 'wbox_pmf_m3_v1', 'hist': W['hist'], 'cert': W['cert'], 'open': W['open']}
    if W['cert'] or W['open']:
        raise SystemExit('NOT COMPLETE: cert %d open %d' % (len(W['cert']), len(W['open'])))
    w0, w1, q0, q1, s0, s1 = [Fr(x) for x in W['box']]
    TR = json.load(open(LT.GX))
    cls = sorted(W['classes'], key=lambda k: (EM.KEYSE.index(k.split(':')[0]), int(k.split(':')[1])))
    assert len(cls) == 120, len(cls)
    order, first = [], {}
    for k in cls:
        t = W['classes'][k]
        js = class_tree_leaves(t, W['root'])
        first[k] = len(order)
        order += js
    newix = {j: i for i, j in enumerate(order)}
    recs = [L[j] for j in order]
    tags = [EM.KEYSE.index(r['key']) for r in recs]
    for r in recs:
        D = r['D']
        p = [Fr(x) for x in r['part']]
        assert D['k'] == 4 and D['n'] == 7 and EM.KK[r['key']] == 3, ('record shape', r['key'], r['idx'])
        assert EM.qchkN(4, D['pc'], D['h'], EM.LK4(p[0], p[2], p[4], p[3], r['key']), EM.HK4(p[1], p[3], p[5], p[2], r['key'])), ('record box misses its part', r['key'], r['idx'])
    t0 = time.time()
    need_fn = None
    if os.environ.get('LEAF_ROUTER'):
        import leafneed_v2 as LN
        need_fn = lambda U: LN.need_radius(W['slot'], 'S6', (w0, w1, q0, q1, s0, s1), U)[0]
    u4 = U4S.u4_s6(EM, recs, w0, w1, q0, q1, s0, s1, rmin, rep, need_fn=need_fn)
    if u4 is None:
        json.dump(rep, open(os.path.join(out, 'emit_%s.json' % mod.replace('.', '_')), 'w'), indent=1)
        raise SystemExit('U4 FAIL%s %s' % ((' NEED %.4f' % rep['need']) if rep.get('need_raised') else '', rep.get('u4try', [])[-3:]))
    U4, cs, aU, R = u4
    rep['secs_u'] = round(time.time() - t0, 1)
    phL = [('phA', U4S.ePhU4S(1, U4, cs, aU)), ('phB', U4S.ePhU4S(3, U4, cs, aU))]
    phix = {i: ('phB' if EM.KW[EM.KEYSE[i]] == 2 else 'phA') for i in range(10)}
    t0 = time.time()
    import light_rec_v3 as LR
    PHD = dict(phL)
    DCs = []
    for i, r in enumerate(recs):
        kd = TR['kinds'][r['key']]
        DC = LG.cubic(r, kd['rows'])
        kc, why = LG.light_kill(DC, kd['kills'], r['kill'] if r.get('kill') in kd['kills'] else LG.menu_of(kd['kills'])[r['kc']], [PHD[phix[tags[i]]]])
        if kc is None:
            rep['light_fail'] = '%s:%s part %s %s' % (r['key'], r['idx'], r['part'], why)
            json.dump(rep, open(os.path.join(out, 'emit_%s.json' % mod.replace('.', '_')), 'w'), indent=1)
            raise SystemExit('LIGHT FAIL ' + rep['light_fail'])
        r['_kc'] = kc
        r['rect'] = LG.slots_ok(DC, r['rect'])
        DCs.append(DC)
    hulls = {}
    for k in cls:
        n = len(class_tree_leaves(W['classes'][k], W['root']))
        rs = recs[first[k]:first[k] + n]
        hulls[k] = [[min(x['rect'][c][0] for x in rs), max(x['rect'][c][1] for x in rs), min(x['rect'][c][2] for x in rs), max(x['rect'][c][3] for x in rs)] for c in range(7)]
        for x in rs:
            x['rect'] = hulls[k]
    for i, r in enumerate(recs):
        r['_pack'] = LR.pack_crec(DCs[i], r['rect'])
    rep['secs_prepare'] = round(time.time() - t0, 1)
    CFG, E3, SC = EM.CFG, EM.E3, EM.SC
    MG = [E3.zbound(w0, w1, x) * E3.zbound(q0, q1, y) * E3.zbound(s0, s1, z) for (x, y, z) in CFG['exg']]
    LNG, LDG = [m.numerator for m in MG], [m.denominator for m in MG]
    TT = {}
    for (sk, bk, c, gi) in CFG['tiesg']:
        TT[(sk, bk)] = (c, c, LNG[gi], LDG[gi], True)
        TT[(bk, sk)] = (c, c, LNG[gi], LDG[gi], False)
    KAPS = {'kC': int(Fr(2 * SC) / (q1 ** 12 * w1 ** 12)), 'kCT': int(Fr(2 * SC) / (q1 ** 12 * w1 ** 12 * s1 ** 6)),
            'kD': int(Fr(2 * SC) / (q1 ** 12 * w1 ** 28)), 'kDT': int(Fr(2 * SC) / (q1 ** 12 * w1 ** 28 * s1 ** 6))}
    TA = {}
    for (x, y), (c, kn) in CFG['tieA'].items():
        TA[(x, y)] = (c, c, KAPS[kn])
        TA[(y, x)] = (c, c, KAPS[kn])
    ctag = [EM.KEYSE.index(k.split(':')[0]) for k in cls]
    SCL = None
    if os.environ.get('PAIRTEST', 'M3') == 'M3':
        import npa_pairscale_v1 as PSCL
        SCL = PSCL.Scale('FS6', w0, w1, q0, q1, s0, s1)
    rep['pairtest'] = 'M3' if SCL is not None else 'M1'
    badp, how = [], {}
    for i in range(len(cls)):
        for j in range(i + 1, len(cls)):
            m_ = (pairM3(hulls[cls[i]], hulls[cls[j]], ctag[i], ctag[j], TT, TA, SCL) if SCL is not None else
                  EM.pairM(hulls[cls[i]], hulls[cls[j]], ctag[i], ctag[j], TT, TA))
            if m_ is None:
                badp.append([cls[i], cls[j]])
            else:
                how[m_] = how.get(m_, 0) + 1
    rep['pairs'] = how
    rep['bad_pairs'] = badp[:50]
    if badp:
        json.dump(rep, open(os.path.join(out, 'emit_%s.json' % mod.replace('.', '_')), 'w'), indent=1)
        raise SystemExit('PAIRS FAIL %d (sample %s)' % (len(badp), badp[:5]))
    base = os.path.join(srcdir, *mod.split('.'))
    os.makedirs(base, exist_ok=True)
    EM.wr(os.path.join(base, 'UD.lean'), U4S.ud_u4s(mod, U4, cs, aU))
    SK = {i: set(range(7)) for i in range(10)}
    lr = write_pm_sem(LG, mod, srcdir, recs, tags, SK, phL, phix, (w0, w1, q0, q1, s0, s1), (KAPS['kC'], KAPS['kCT'], KAPS['kD'], KAPS['kDT']), LNG, LDG,
                      W, cls, first, newix, batch, scale=SCL)
    rep['modules'] = lr['modules']
    rep['leaves'] = len(recs)
    rep['U4R'] = R
    rep['KAPS'] = KAPS
    json.dump(rep, open(os.path.join(out, 'emit_%s.json' % mod.replace('.', '_')), 'w'), indent=1)
    print('EMITTED %s (wbox_v1): classes %d leaves %d U4 R %.3g aU %d ncs %d pairs %s modules %d' % (mod, len(cls), len(recs), R, aU, len(cs), how, len(lr['modules'])), flush=True)


def write_pm_sem(LG, mod, outdir, recs, tags, SK, ph, phix, box, kaps, LNG, LDG, W, cls, first, newix, batch, scale=None):
    lm, hm, kf, m = 'NPRLF2L.KeyPMF2', 'NPRLF2.KeyPMF2LV1', 'NPRLF2.KF6EK.kfF10e', 10
    NR, K = len(recs), len(cls)
    base = os.path.join(outdir, *mod.split('.'))
    os.makedirs(base, exist_ok=True)
    kcs, packs, PH = [], [], {}
    for r in recs:
        kcs.append(r['_kc'])
        p = r['_pack']
        packs.append(p)
        PH.setdefault((p[0], p[1]), len(PH))
    U = ['import KT4L.Defs', '', LG.HDL, '/-! # %s.LU (npaRLF2 npa_wbox_v1): parameter boxes and phase test expressions of the whole-box piece -/' % mod, '', 'namespace %s' % mod, 'open KT4L', '']
    for (P, h), j in PH.items():
        U += ['noncomputable def bP%d : Nat := %s' % (j, LG.num(P)), 'noncomputable def bh%d : Nat := %s' % (j, LG.num(h))]
    U += ['noncomputable def %s : LE := %s' % (n, LG.le(LG.tup(e))) for n, e in ph] + ['', 'end %s' % mod, '']
    files = {'LU': '\n'.join(U)}
    nb = (NR + batch - 1) // batch
    for b in range(nb):
        Lt = ['import KT4X.CokL', 'import %s' % lm, 'import %s.LU' % mod, '', LG.HDL, '/-! # %s.L%d (npaRLF2 npa_wbox_v1): light leaf records -/' % (mod, b), '', 'namespace %s' % mod, 'open KT4L', '']
        for i in range(b * batch, min(NR, (b + 1) * batch)):
            p, a = packs[i], tags[i]
            j = PH[(p[0], p[1])]
            Lt += ['/-- %s %s part %s -/' % (recs[i]['key'], recs[i]['idx'], ' '.join(recs[i]['part'])),
                   'noncomputable def r%04d : KT4X.CRec := ⟨bP%d, bh%d, %s⟩' % (i, j, j, LG.num(p[2])),
                   'theorem ok%04d : KT4X.cA2 %s.k%d r%04d [KT4X.kill %s.k%d %d, %s] = true := by decide +kernel' % (i, lm, a, i, lm, a, kcs[i], phix[a]), '']
        files['L%d' % b] = '\n'.join(Lt + ['end %s' % mod, ''])
    w0, w1, q0, q1, s0, s1 = box
    W6 = ' '.join(ql(x) for x in box)
    ilist = lambda xs: '[%s]' % ', '.join('(%d)' % int(x) for x in xs)
    phlean = 'NPAL1.FUV.ePhGM NPRLF2.PF6XGU4.eMF4S NPRLF2.PF6XGU4.eWF4S (NPRLF2.PF6XGU4.eCWF4S D4.toKDataA cs (NPRLF1.PF6ST.mF10 %s)) aU'
    fin = lambda j, n: '⟨%d, by decide⟩' % j
    P = ['import %s' % hm, ('import NPRLF2M3.PieceF6SemM3V1' if scale is not None else 'import NPRL1.PieceF6SemV1'), 'import %s.UD' % mod] + ['import %s.L%d' % (mod, b) for b in range(nb)] + ['', 'set_option linter.all false', LG.HDL,
         '/-! # %s.Piece (npaRLF2 npa_wbox_v1): the PM F WHOLE-BOX piece (NPRL1.F6SEM.pieceF6Sem) over w [%s, %s], q [%s, %s], s [%s, %s] (T = s^6): %d classes, %d light leaf records (kt4Fast1 cA2), every class on its own tree of cuts, ONE order-4 router tube, one hull rectangle per class -/' % ((mod,) + tuple(box) + (K, NR)), '',
         'namespace %s' % mod, '', 'open HA1.GK CHTail.GK L8B.F1.Iv HA1.GK.TM2 HRA1.RA NPAL1.RAG NPAL1.FNR', 'open KT4B (toCE toD)', 'open NPASUB NPASUB.SC',
         'open NPRL1.SEM (RecSemN RectFactN orMem tubeOf RecSemN_of_RecOK4NGT RectFactN_of_rectOK RecSemN_or RectFactN_or)',
         'open NPRL1.F6SEM (HinF6 tubeU4 HinF6_of_disc HinF6_or uniqU4 cutWS cutQS cutSS hqT1)', 'open NPRL1.FS (inBoxS boxOKS baseS_of_box)', '', 'noncomputable section', '',
         'def RcL : List KT4X.CRec := [%s]' % ', '.join('r%04d' % i for i in range(NR)),
         'def tagL : List (Fin %d) := [%s]' % (m, ', '.join(map(str, tags))), 'def kcL : List Nat := [%s]' % ', '.join(map(str, kcs)),
         'def onL : List (List Bool) := [%s]' % ', '.join('[%s]' % ', '.join('true' if c in SK.get(a, ()) else 'false' for c in range(7)) for a in range(m)),
         'def rec (i : Fin %d) : KT4L.Rec := KT4X.ofC (RcL.getD i.val r0000)' % NR, 'def rcF (i : Fin %d) : Nat := KT4X.rcC (RcL.getD i.val r0000)' % NR,
         'def tag (i : Fin %d) : Fin %d := tagL.getD i.val 0' % (NR, m), 'def kcN (i : Fin %d) : Nat := kcL.getD i.val 0' % NR,
         'def phL (a : Fin %d) : KT4L.LE := match a with' % m] + ['  | ⟨%d, _⟩ => %s' % (a, phix[a]) for a in range(m)] + ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % m,
         'def es (i : Fin %d) : List KT4L.LE := [KT4X.kill (%s.KL (tag i)) (kcN i), phL (tag i)]' % (NR, hm), 'def on (a : Fin %d) : Nat → Bool := fun c => (onL.getD a.val []).getD c false' % m,
         'def T (i : Fin %d) : KDataT := twin (toD (%s.KL (tag i)) (rec i))' % (NR, hm), 'def Qs (i : Fin %d) : Nat → CE := QsC (toD (%s.KL (tag i)) (rec i))' % (NR, hm),
         'def cenT (i : Fin %d) : Nat → Int := (toD (%s.KL (tag i)) (rec i)).pc' % (NR, hm), 'def widT (i : Fin %d) : Nat → Int := (toD (%s.KL (tag i)) (rec i)).h' % (NR, hm),
         'def kc (i : Fin %d) : NPRL1.CUT.KTree := NPRL1.CUT.KTree.leaf (kcN i)' % NR, 'def R (i : Fin %d) : NPTL1.PT2.RectZ := NPRL1.LGT.rectOf (on (tag i)) (rcF i)' % NR, '',
         'theorem facts : ∀ i : Fin %d, KT4Y.FactsA (%s.KL (tag i)) (rec i) (es i) (rcF i) := fun i => match i with' % (NR, hm)] + [
         '  | ⟨%d, _⟩ => KT4Y.cA2_facts %s.ok%d ok%04d' % (i, lm, tags[i], i) for i in range(NR)] + ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % NR, '',
         'theorem kcLt : ∀ i : Fin %d, kcN i < %d := by decide +kernel' % (NR, len(LG.MENU13)), '']
    for a in range(m):
        P += ['theorem phEq%d : toCE (phL ⟨%d, by decide⟩) = %s :=' % (a, a, phlean % ('⟨%d, by decide⟩' % a)), '  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)']
    P += ['', 'theorem phEq : ∀ a : Fin %d, toCE (phL a) = %s := fun a => match a with' % (m, phlean % 'a')] + ['  | ⟨%d, _⟩ => phEq%d' % (a, a) for a in range(m)] + [
          '  | ⟨n + %d, h⟩ => absurd h (by omega)' % m, '',
          'theorem okAllT : ∀ i : Fin %d, NPRL1.CUT.RecOK4NGT certAny (%s (tag i)) 3 (Qs i) (cenT i) (widT i) (kc i) (T i) := fun i =>' % (NR, kf),
          '  NPRL1.LGT.recOK (%s (tag i)) (%s.keyAll (tag i)) (facts i) (kcN i) _ (List.mem_cons_self) (%s.killAll (tag i) (kcN i) (kcLt i))' % (kf, hm, hm), '',
          'theorem cPhAll : ∀ i : Fin %d, certAny.pos (T i) (CHTail.GK.csubst (NPTL1.PT2.shF 3 7 3 (Qs i)) (%s)) = true := fun i =>' % (NR, phlean % '(tag i)'),
          '  NPRL1.LGT.posOf (facts i) (phL (tag i)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag i))', '',
          'theorem cRAll : ∀ i : Fin %d, NPTL1.PT2.rectOK certAny (T i) (NPTL1.PT2.shF (%s (tag i)).k (%s (tag i)).kd.n 3 (Qs i)) (%s (tag i)).k (%s (tag i)).kd.n (R i) = true := fun i =>' % ((NR,) + (kf,) * 4),
          '  NPRL1.LGT.rectOKK (%s (tag i)) (%s.keyAll (tag i)) (facts i) (on (tag i))' % (kf, hm), '']
    ctags = [EM.KEYSE.index(k.split(':')[0]) for k in cls]
    two = os.environ.get('PIECEFORM') == '2'
    hbw = ['theorem hBW : boxOKS %s = true := by decide +kernel' % W6, '']
    P += ['def tagCL : List (Fin %d) := [%s]' % (m, ', '.join(map(str, ctags))), 'def flL : List Nat := [%s]' % ', '.join(str(first[k]) for k in cls)] + ([
          'def RcFC : List Nat := [%s]' % ', '.join('KT4X.rcC (RcL.getD %d r0000)' % first[k] for k in cls),
          'def RcN (i : Nat) : NPTL1.PT2.RectZ := NPRL1.LGT.rectOf (on (tagCL.getD i 0)) (RcFC.getD i 0)'] if two else [
          'def RcN (i : Nat) : NPTL1.PT2.RectZ := NPRL1.LGT.rectOf (on (tagCL.getD i 0)) (KT4X.rcC (RcL.getD (flL.getD i 0) r0000))']) + [
          'def tagC (i : Fin %d) : Fin %d := tagCL.getD i.val 0' % (K, m), 'def Rc (i : Fin %d) : NPTL1.PT2.RectZ := RcN i.val' % K, '',
          'theorem haU : (0 : Int) ≤ aU := by decide', ''] + (hbw if two else [])
    boxtxt = lambda bx: ' '.join(ql(Fr(x)) for x in bx)
    cut = {0: 'cutWS', 1: 'cutQS', 2: 'cutSS'}
    G = []
    memL, semL, hinL, hRL = [], [], [], []
    for ci, k in enumerate(cls):
        t = W['classes'][k]
        a = ctags[ci]
        Kd = '(%s ⟨%d, by decide⟩)' % (kf, a)

        def node(nm, path):
            nd = t[nm]
            bx = boxtxt(nd['box'])
            nid = 'c%03d%s' % (ci, path)
            if 'leaf' in nd:
                j = newix[nd['leaf']]
                J = '⟨%d, by decide⟩' % j
                G.extend([
                    'theorem hB_%s : boxOKS %s = true := by decide +kernel' % (nid, bx),
                    'theorem hq_%s : NPRLF1.KF6E.qchkN 3 (cenT %s) (widT %s) (NPRLF2.KF6EK.LKFe %s %s %s (tag %s)) (NPRLF2.KF6EK.HKFe %s %s %s (tag %s)) = true := by decide +kernel' % (
                        nid, J, J, ql(nd['box'][0]), ql(nd['box'][2]), ql(nd['box'][4]), J, ql(nd['box'][1]), ql(nd['box'][3]), ql(nd['box'][5]), J),
                    'def m_%s : (Nat → ℝ) → (Nat → ℂ) → Prop := tubeOf (%s (tag %s)) (Qs %s) (cenT %s) (T %s)' % (nid, kf, J, J, J, J),
                    'theorem s_%s : RecSemN (inBoxS %s) %s m_%s :=' % (nid, bx, Kd, nid),
                    '  RecSemN_of_RecOK4NGT (okAllT %s) _ (hqT1 hB_%s (tag %s) (cenT %s) (widT %s) hq_%s)' % (J, nid, J, J, J, nid),
                    'theorem cR_%s : NPTL1.PT2.rectOK certAny (T %s) (NPTL1.PT2.shF (%s (tag %s)).k (%s (tag %s)).kd.n 3 (Qs %s)) (%s (tag %s)).k (%s (tag %s)).kd.n (Rc ⟨%d, by decide⟩) = true := by' % (
                        nid, J, kf, J, kf, J, J, kf, J, kf, J, ci)] + (
                    ['  exact cRAll %s' % J] if j == first[k] else
                    ['  have e : rcF %s = rcF ⟨%d, by decide⟩ := by decide +kernel' % (J, first[k]), '  have h := cRAll %s' % J, '  unfold R at h', '  rw [e] at h', '  exact h']) + [
                    'theorem r_%s : RectFactN (inBoxS %s) %s m_%s (Rc ⟨%d, by decide⟩) :=' % (nid, bx, Kd, nid, ci),
                    '  RectFactN_of_rectOK (okAllT %s) _ (hqT1 hB_%s (tag %s) (cenT %s) (widT %s) hq_%s) _ cR_%s' % (J, nid, J, J, J, nid, nid),
                    'theorem h_%s : HinF6 (inBoxS %s) (tubeU4 D4 cs) ⟨%d, by decide⟩ m_%s :=' % (nid, bx, a, nid),
                    '  HinF6_of_disc certAny certAny D4 cs hcs rfl rfl aU haU (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)',
                    '    (tag %s) (T %s) (Qs %s) (cenT %s) (widT %s) (kc %s) (okAllT %s) (cPhAll %s) _ (baseS_of_box hB_%s) (hqT1 hB_%s (tag %s) (cenT %s) (widT %s) hq_%s)' % (
                        J, J, J, J, J, J, J, J, nid, nid, J, J, J, nid), ''])
                return nid, bx
            lo, blo = node(nd['lo'], path + 'l')
            hi, bhi = node(nd['hi'], path + 'h')
            G.extend([
                'def m_%s : (Nat → ℝ) → (Nat → ℂ) → Prop := orMem (inBoxS %s) m_%s (inBoxS %s) m_%s' % (nid, blo, lo, bhi, hi),
                'theorem s_%s : RecSemN (inBoxS %s) %s m_%s := RecSemN_or (%s %s) s_%s s_%s' % (nid, bx, Kd, nid, cut[nd['ax']], ql(nd['v']), lo, hi),
                'theorem r_%s : RectFactN (inBoxS %s) %s m_%s (Rc ⟨%d, by decide⟩) := RectFactN_or r_%s r_%s' % (nid, bx, Kd, nid, ci, lo, hi),
                'theorem h_%s : HinF6 (inBoxS %s) (tubeU4 D4 cs) ⟨%d, by decide⟩ m_%s := HinF6_or h_%s h_%s' % (nid, bx, a, nid, lo, hi), ''])
            return nid, bx
        rid, _ = node(W['root'], '')
        memL.append(rid)
    P += G
    P += ['def memC : Fin %d → (Nat → ℝ) → (Nat → ℂ) → Prop := fun i => match i with' % K] + ['  | ⟨%d, _⟩ => m_%s' % (i, memL[i]) for i in range(K)] + [
          '  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
          'theorem semC : ∀ i : Fin %d, RecSemN (inBoxS %s) (%s (tagC i)) (memC i) := fun i => match i with' % (K, W6, kf)] + [
          '  | ⟨%d, _⟩ => s_%s' % (i, memL[i]) for i in range(K)] + ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
          'theorem hinC : ∀ i : Fin %d, HinF6 (inBoxS %s) (tubeU4 D4 cs) (tagC i) (memC i) := fun i => match i with' % (K, W6)] + [
          '  | ⟨%d, _⟩ => h_%s' % (i, memL[i]) for i in range(K)] + ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
          'theorem hRC : ∀ i : Fin %d, RectFactN (inBoxS %s) (%s (tagC i)) (memC i) (Rc i) := fun i => match i with' % (K, W6, kf)] + [
          '  | ⟨%d, _⟩ => r_%s' % (i, memL[i]) for i in range(K)] + ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
          'def LNg : Nat → Int := fun g => (%s : List Int).getD g 0' % ilist(LNG), 'def LDg : Nat → Int := fun g => (%s : List Int).getD g 0' % ilist(LDG), '',
          ] + (['def M0 : Nat → Int := %s' % scale.lean_args()[0], 'def M1 : Nat → Int := %s' % scale.lean_args()[1], ''] if scale is not None else []) + [
          'def check (i j : Nat) : Bool :=', ('  NPRL1.PSC.pairM3 (RcN i)' if scale is not None else '  NPAMMW1.PR4.pairM (RcN i)') + ' (RcN j) (decide (tagCL.getD i 0 = tagCL.getD j 0))',
          '    (NPRLF1.TF6.commF10 (tagCL.getD i 0) (tagCL.getD j 0)) GBC146C1.NPAK.sgC (%s (tagCL.getD j 0)).kd.n' % kf,
          '    (NPRLF1.TF6.tieF10g LNg LDg (tagCL.getD i 0) (tagCL.getD j 0)) (NPRLF1.TF6.tieAF10 %d %d %d %d (tagCL.getD i 0) (tagCL.getD j 0))' % tuple(kaps) + (' (NPRL1.PSC.FS6F.tieSF M0 M1 (tagCL.getD i 0) (tagCL.getD j 0))' if scale is not None else ''), '',
          'theorem pairsOK : pairsB %d check = true := by decide +kernel' % K, ''] + ([] if two else hbw) + [
          '/-- **the PM F WHOLE-BOX piece** (NPRL1.F6SEM.pieceF6Sem): every class on its own tree of cuts with light order-4 leaf records, ONE order-4 router tube -/',
          'def piece : RGK1.D3G.PieceC (D3ASM1.Core.LeadCoreSU 1) :=',
          (('  NPRLF2M3.F6SEMM3.pieceF6SemM3 %s hBW' if scale is not None else '  NPRL1.F6SEM.pieceF6Sem %s hBW') + ' (by norm_num) (by norm_num)') % W6,
          '    (tubeU4 D4 cs) (uniqU4 hBW D4 cs rfl rfl hUq (by decide +kernel))',
          '    LNg LDg (by decide) (by decide +kernel)',
          '    %d %d %d %d (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)' % tuple(kaps) + (' M0 M1 (by decide +kernel)' if scale is not None else ''),
          '    %d tagC memC semC hinC Rc hRC' % K,
          '    (fun i j h => pairs_of_pairsB %d check pairsOK i j h) (by norm_num)' % K, '', 'end', '', 'end %s' % mod, '', '#print axioms %s.piece' % mod, '']
    files['Piece'] = '\n'.join(P).replace('\ndef ', '\nnoncomputable def ')
    for n, txt in files.items():
        with open(os.path.join(base, n + '.lean'), 'w') as f:
            f.write(txt)
    return {'modules': ['%s.LU' % mod, '%s.UD' % mod] + ['%s.L%d' % (mod, b) for b in range(nb)] + ['%s.Piece' % mod]}
