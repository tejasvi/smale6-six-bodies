#!/usr/bin/env python3

import hashlib
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'ptmlib'))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, 'nk'))
import ptmc1_base_v1 as B
import ptmc1_rb_v1 as RB
import ptmc1_rb_v2 as RB2
import ln_ptm_v2 as LN
import neck1h_kill_v4 as NK

NK_SHA16 = '08457825446d1e1d'
BINOM = [[1]]
for _m in range(1, 20):
    BINOM.append([1] + [BINOM[-1][r - 1] + BINOM[-1][r] for r in range(1, _m)] + [1])

def sub_comp(ly, comp, dim, sigma):

    D = 2 * ly.d + 1
    M = ly.d
    acc = {}
    for idx, c in LN.coeffs(ly, comp).items():
        e = [idx % D, (idx // D) % D, idx // (D * D)]
        m = e[dim]
        for r in range(m + 1):
            f = list(e)
            f[dim] = r
            j = f[0] + f[1] * D + f[2] * D * D
            acc[j] = acc.get(j, 0) + c * BINOM[m][r] * (sigma ** (m - r)) * (1 << (M - m))
    out = {}
    half = 1 << (M - 1)
    for j, v in acc.items():
        q = (abs(v) + half) >> M
        if q:
            out[j] = q if v > 0 else -q
    return LN.from_coeffs(ly, out)

def sub_pair(ly, pair, dim, sigma):
    return (sub_comp(ly, pair[0], dim, sigma), sub_comp(ly, pair[1], dim, sigma))

def sub_rec(ly, rec, dim, sigma):
    r = dict(rec)
    r['cen'] = [sub_pair(ly, p, dim, sigma) for p in rec['cen']]
    r['Y'] = [[sub_pair(ly, p, dim, sigma) for p in row] for row in rec['Y']]
    r['seed'] = [sub_pair(ly, p, dim, sigma) for p in rec['seed']]
    r['atoms'] = []
    return r

def sub_box(cs, hs, dim, sigma):
    assert hs[dim] % 2 == 0, 'odd half width'
    cs2, hs2 = list(cs), list(hs)
    cs2[dim] = cs[dim] + sigma * (hs[dim] // 2)
    hs2[dim] = hs[dim] // 2
    return cs2, hs2

def tubes_and_kill(ly, ch, KU, KF, rU, rF, cs, hs):

    ps = RB.pins(ly, cs, hs)
    okU = RB2.tubeBT(ly, KU, ps, rU)
    if not okU:
        return False, False, None, None
    cenM, _ = B.mkAll(ly, rU['cen'])
    zp = [B.adde(cenM[j], rU['rad'][j]) for j in range(2)]
    okF = RB2.tubeBT(ly, dict(KF, KP=[], KO=[]), ps + zp, dict(rF, atoms=[]))
    if not okF:
        return True, False, None, None
    seeds, atoms = NK.kill_record(ly, ch, rF, ps + zp)
    return True, True, seeds, atoms

def kind_of(atoms):
    if atoms is None:
        return 'none'
    return 'T2' if atoms and atoms[0][0] == 'imNe' else 'K'

def probe(ddir, picks):
    LN.set_sc(96)
    ly = B.Lay(3, 9, 96, 256)
    FU, OU = LN.prog_U()
    KU = RB.make_kind(ly, 2, FU, OU)
    kc = {}
    for fname, cname in picks:
        t0 = time.time()
        dat = json.load(open(os.path.join(ddir, fname)))
        ch = dat['classes'][cname]['chart']
        if ch not in kc:
            FF, OF = LN.prog_F(ch)
            KP, KO = NK.kill_prog(ch)
            kc[ch] = RB.make_kind(ly, LN.NF[ch], FF, OF, KP=KP, KO=KO, nzI=[5] if LN.NF[ch] == 6 else [])
        KF = kc[ch]
        rU, rF, info = LN.class_records(ly, dat, cname, KU, KF)
        cs, hs = LN.box_pins(dat['box'])
        okU, okF, seeds, atoms = tubes_and_kill(ly, ch, KU, KF, rU, rF, cs, hs)
        msg = '%s:%s chart %s kind %s | parent U %s F %s kill %s' % (
            fname, cname, ch, dat['classes'][cname]['kind'], okU, okF, kind_of(atoms))
        if okU and okF:
            ps = RB.pins(ly, cs, hs)
            cenM, _ = B.mkAll(ly, rU['cen'])
            zp = [B.adde(cenM[j], rU['rad'][j]) for j in range(2)]
            rep = NK.kill_report(ly, ch, dict(rF, seed=seeds), ps + zp)
            if rep.get('diag'):
                KP_, KO_, _, _, lay = NK._prog(ch)
                ks = [lay['K0'] + k for k in range(lay['KMAX'] + 1)] + [lay['Kf0'] + k for k in range(lay['KMAX'] + 1)]
                ratios = ['%.2f' % (rep['diag'][k][1] / rep['diag'][k][0]) if rep['diag'][k][0] > 0 else 'inf' for k in ks]
                msg += ' | tail/|const| K3 R^0..8 %s K3f R^0..8 %s' % (' '.join(ratios[:9]), ' '.join(ratios[9:]))
        print(msg, flush=True)
        for dim in range(3):
            for sigma in (-1, 1):
                try:
                    cs2, hs2 = sub_box(cs, hs, dim, sigma)
                except AssertionError as ex:
                    print('  dim %d sigma %+d: %s' % (dim, sigma, ex), flush=True)
                    continue
                okU2, okF2, s2, a2 = tubes_and_kill(ly, ch, KU, KF, sub_rec(ly, rU, dim, sigma), sub_rec(ly, rF, dim, sigma),
                                                    cs2, hs2)
                print('  dim %d sigma %+d: U %s F %s kill %s' % (dim, sigma, okU2, okF2, kind_of(a2)), flush=True)
        print('  (%.1f s)' % (time.time() - t0), flush=True)

def encdiag(ddir, picks):

    import ptmc1_rb_v5 as RB5
    LN.set_sc(96)
    ly = B.Lay(3, 9, 96, 256)
    FU, OU = LN.prog_U()
    KU = RB.make_kind(ly, 2, FU, OU)
    for fname, cname in picks:
        dat = json.load(open(os.path.join(ddir, fname)))
        ch = dat['classes'][cname]['chart']
        FF, OF = LN.prog_F(ch)
        KP, KO = NK.kill_prog(ch)
        KF = RB.make_kind(ly, LN.NF[ch], FF, OF, KP=KP, KO=KO, nzI=[5] if LN.NF[ch] == 6 else [])
        rU, rF, info = LN.class_records(ly, dat, cname, KU, KF)
        rF = dict(rF, kind=1)
        cs, hs = LN.box_pins(dat['box'])
        ps = RB.pins(ly, cs, hs)
        dU = RB5.dec_tubeS(ly, RB5.enc_tubeS(ly, rU))
        cenM, _ = B.mkAll(ly, dU['cen'])
        zp = [B.adde(cenM[j], dU['rad'][j]) for j in range(2)]
        seeds, atoms = NK.kill_record(ly, ch, rF, ps + zp)
        KF0 = dict(KF, KP=[], KO=[])
        print('%s:%s F tube WITHOUT kill program: plain seeds %s, kill seeds %s; seed0 plain == kill %s' % (
            fname, cname, RB2.tubeBT(ly, KF0, ps + zp, rF), RB2.tubeBT(ly, KF0, ps + zp, dict(rF, seed=seeds)),
            rF['seed'][0] == seeds[0]), flush=True)
        r1 = dict(rF, seed=seeds, atoms=atoms)
        raw = RB2.tubeBT(ly, KF, ps + zp, r1)
        noat = RB2.tubeBT(ly, KF, ps + zp, dict(r1, atoms=[]))
        d1 = RB5.dec_tubeS(ly, RB5.enc_tubeS(ly, r1))
        enc = RB2.tubeBT(ly, KF, ps + zp, d1)
        diff = [k for k in ('cen', 'rad', 'Y', 'seed', 'atoms') if d1[k] != r1[k]]
        print('%s:%s chart %s kill %s | tubeBT raw %s (without atoms %s) after v5 round trip %s | parts changed by v5: %s' % (
            fname, cname, ch, kind_of(atoms), raw, noat, enc, diff or 'none'), flush=True)
        if atoms:
            outs, g = RB2.tubeOutsT(ly, KP, KO, r1['cen'], r1['rad'], ps + zp, r1['seed'])
            print('  outs eval %s; atoms: %s' % (g, ['%s:%s' % (a[0], RB2.kaB(ly, outs, a)) for a in atoms]), flush=True)

def probe8(ddir, picks):

    LN.set_sc(96)
    ly = B.Lay(3, 9, 96, 256)
    FU, OU = LN.prog_U()
    KU = RB.make_kind(ly, 2, FU, OU)
    kc = {}
    for fname, cname in picks:
        t0 = time.time()
        dat = json.load(open(os.path.join(ddir, fname)))
        ch = dat['classes'][cname]['chart']
        if ch not in kc:
            FF, OF = LN.prog_F(ch)
            KP, KO = NK.kill_prog(ch)
            kc[ch] = RB.make_kind(ly, LN.NF[ch], FF, OF, KP=KP, KO=KO, nzI=[5] if LN.NF[ch] == 6 else [])
        KF = kc[ch]
        rU, rF, info = LN.class_records(ly, dat, cname, KU, KF)
        cs, hs = LN.box_pins(dat['box'])
        nok = 0
        for s0 in (-1, 1):
            for s1 in (-1, 1):
                for s2 in (-1, 1):
                    U2, F2, c2, h2 = rU, rF, cs, hs
                    for dim, sg in ((0, s0), (1, s1), (2, s2)):
                        U2, F2 = sub_rec(ly, U2, dim, sg), sub_rec(ly, F2, dim, sg)
                        c2, h2 = sub_box(c2, h2, dim, sg)
                    okU, okF, sd, at = tubes_and_kill(ly, ch, KU, KF, U2, F2, c2, h2)
                    nok += int(okU and okF and at is not None)
                    print('  %s:%s octant (%+d %+d %+d): U %s F %s kill %s' % (fname, cname, s0, s1, s2, okU, okF, kind_of(at)),
                          flush=True)
        print('%s:%s chart %s: %d / 8 octants with tubes + kill (%.1f s)' % (fname, cname, ch, nok, time.time() - t0), flush=True)

def radprobe(ddir, picks):

    LN.set_sc(96)
    ly = B.Lay(3, 9, 96, 256)
    FU, OU = LN.prog_U()
    KU = RB.make_kind(ly, 2, FU, OU)
    for fname, cname in picks:
        dat = json.load(open(os.path.join(ddir, fname)))
        ch = dat['classes'][cname]['chart']
        FF, OF = LN.prog_F(ch)
        KF0 = RB.make_kind(ly, LN.NF[ch], FF, OF, nzI=[5] if LN.NF[ch] == 6 else [])
        rU, rF, info = LN.class_records(ly, dat, cname, KU, KF0)
        cs, hs = LN.box_pins(dat['box'])
        ps = RB.pins(ly, cs, hs)
        cenM, _ = B.mkAll(ly, rU['cen'])
        zp = [B.adde(cenM[j], rU['rad'][j]) for j in range(2)]
        row = []
        for k in range(0, 11):
            r2 = dict(rF, rad=[x << k for x in rF['rad']])
            okT = RB2.tubeCheckT(ly, KF0['FP'], KF0['FO'], KF0['JP'], KF0['JO'], r2['cen'], r2['rad'], r2['Y'], ps + zp, r2['seed'])
            okN = RB.nzB(ly, r2['cen'], r2['rad'], KF0['nzI'])
            row.append('k%d T%d N%d' % (k, int(okT), int(okN)))
        print('%s:%s chart %s | F radius x 2^k: %s' % (fname, cname, ch, '  '.join(row)), flush=True)

def ratios(ly, x):

    r0, i0 = B.dig0(ly, x[0]), B.dig0(ly, x[1])
    C = (r0 * r0 + i0 * i0) ** 0.5
    if C == 0:
        return float('inf'), float('inf')
    disc = (B.nsub(B.l1N(ly, x[0]) + B.l1N(ly, x[1]), abs(r0) + abs(i0)) + x[3]) / C
    cr, ci = r0 / C, i0 / C
    re, im = LN.coeffs(ly, x[0]), LN.coeffs(ly, x[1])
    tail = 0.0
    for idx in set(re) | set(im):
        if idx == 0:
            continue
        tail += abs(cr * re.get(idx, 0) + ci * im.get(idx, 0))
    return disc, (tail + x[3]) / C

def dirdiag(ddir, picks):

    LN.set_sc(96)
    ly = B.Lay(3, 9, 96, 256)
    FU, OU = LN.prog_U()
    KU = RB.make_kind(ly, 2, FU, OU)
    for fname, cname in picks:
        dat = json.load(open(os.path.join(ddir, fname)))
        ch = dat['classes'][cname]['chart']
        FF, OF = LN.prog_F(ch)
        KP, KO = NK.kill_prog(ch)
        KF = RB.make_kind(ly, LN.NF[ch], FF, OF, KP=KP, KO=KO, nzI=[5] if LN.NF[ch] == 6 else [])
        rU, rF, info = LN.class_records(ly, dat, cname, KU, KF)
        cs, hs = LN.box_pins(dat['box'])
        ps = RB.pins(ly, cs, hs)
        cenM, _ = B.mkAll(ly, rU['cen'])
        zp = [B.adde(cenM[j], rU['rad'][j]) for j in range(2)]
        seeds = NK.seeds_for(ly, ch, rF, ps + zp, deg=ly.d, q=30)
        KP_, KO_, _, _, lay = NK._prog(ch)
        outs, g = RB2.tubeOutsT(ly, KP_, KO_, rF['cen'], rF['rad'], ps + zp, seeds)
        print('%s:%s chart %s kind %s kpow %s | outs eval %s' % (fname, cname, ch, dat['classes'][cname]['kind'],
                                                                 dat['classes'][cname].get('kpow'), g), flush=True)
        if not g:
            continue
        for nm, base in (('K3', lay['K0']), ('K3f', lay['Kf0'])):
            row = []
            for k in range(lay['KMAX'] + 1):
                d1, d2 = ratios(ly, outs[base + k])
                row.append('k%d %.2f/%.2f' % (k, d1, d2))
            print('  %s R^k disc/dir: %s' % (nm, '  '.join(row)), flush=True)
        row = []
        for k in lay['nz'] + ([lay['A1']] if 'A1' in lay else []):
            d1, d2 = ratios(ly, outs[k])
            row.append('out%d %.2f/%.2f' % (k, d1, d2))
        if 'M5' in lay:
            x = outs[lay['M5']]
            i0 = abs(B.dig0(ly, x[1]))
            imr = (B.nsub(B.l1N(ly, x[1]), i0) + x[3]) / i0 if i0 else float('inf')
            row.append('M5 im-ratio %.2f' % imr)
        print('  nz / A1 disc/dir (outs %s, A1 %s): %s' % (lay['nz'], lay.get('A1'), '  '.join(row)), flush=True)

def main():
    with open(os.path.join(HERE, 'nk', 'neck1h_kill_v4.py'), 'rb') as f:
        assert hashlib.sha256(f.read()).hexdigest()[:16] == NK_SHA16
    if sys.argv[1] == 'probe':
        probe(sys.argv[2], [a.split(':') for a in sys.argv[3:]])
    elif sys.argv[1] == 'encdiag':
        encdiag(sys.argv[2], [a.split(':') for a in sys.argv[3:]])
    elif sys.argv[1] == 'dirdiag':
        dirdiag(sys.argv[2], [a.split(':') for a in sys.argv[3:]])
    elif sys.argv[1] == 'probe8':
        probe8(sys.argv[2], [a.split(':') for a in sys.argv[3:]])
    elif sys.argv[1] == 'radprobe':
        radprobe(sys.argv[2], [a.split(':') for a in sys.argv[3:]])

if __name__ == '__main__':
    main()
