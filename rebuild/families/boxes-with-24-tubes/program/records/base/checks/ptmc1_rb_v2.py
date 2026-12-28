#!/usr/bin/env python3
"""ptmc1_rb_v2: Python side of PTMCore1 v2 (RBCoreV2 / RBoxV2 / BoxV2).

Adds to ptmc1_rb_v1 (frozen; imported unchanged):
* the strict atom ('reNegS', e) in kaB;
* the trie-evaluator checks tubeCheckT / tubeOutsT / tubeBT (same verdicts as the list versions plus the program-size
  guards len < 2^18; the mirror computes them with the list evaluator);
* compact tube records (TubeC): component streams (7-bit digit width w, count c as natR, then c offset-binary digits of
  w bits for the first c kept slots in keptIdx order), encoder enc_comp / enc_tube, decoder dec_comp / dec_tube
  (mirror of compD / decTube), Lean emitters tubec_lean, ka_lean (incl. reNegS).
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ptmc1_base_v1 as B  # noqa: E402
import ptmc1_rb_v1 as RB  # noqa: E402

ZERO = B.ZERO
DEP = 18
LIM = 1 << DEP


def reNegSB(ly, x):
    r0 = abs(B.dig0(ly, x[0]))
    i0 = abs(B.dig0(ly, x[1]))
    rest = B.nsub(B.l1N(ly, x[0]) + B.l1N(ly, x[1]), r0 + i0)
    return (x[2] < ly.HALF) and (B.dig0(ly, x[0]) <= 0) and (rest + x[3] < r0)


def kaB(ly, outs, a):
    if a[0] == 'reNegS':
        m, g = RB.keval(ly, outs, a[1])
        return g and reNegSB(ly, m)
    if a[0] == 'ltQ':
        x, gx = RB.keval(ly, outs, a[1])
        y, gy = RB.keval(ly, outs, a[2])
        qn, qd, l = a[3], a[4], a[5]
        return gx and gy and (x[2] < ly.HALF) and B.loOk(ly, y, l) and (qd * B.hiV(ly, x) < qn * l)
    return RB.kaB(ly, outs, a)


def tubeCheckT(ly, Fp, Fo, Jp, Jo, cenD, rad, YD, pins, seedD, diag=None):
    return len(Fp) < LIM and len(Jp) < LIM and RB.tubeCheckF(ly, Fp, Fo, Jp, Jo, cenD, rad, YD, pins, seedD, diag)


def tubeOutsT(ly, Pg, O, cenD, rad, ps, seedD):
    outs, g = RB.tubeOuts(ly, Pg, O, cenD, rad, ps, seedD)
    return outs, (len(Pg) < LIM and g)


def killBT(ly, KP, KO, cenD, rad, ps, seedD, atoms):
    outs, g = tubeOutsT(ly, KP, KO, cenD, rad, ps, seedD)
    return g and all(kaB(ly, outs, a) for a in atoms)


def keyBT(ly, YP, YO, cenD, rad, ps, seedD, keys):
    outs, g = tubeOutsT(ly, YP, YO, cenD, rad, ps, seedD)
    return g and len(keys) == len(YO) and all(RB.cmLe(p, q) for p, q in zip(outs, keys))


def tubeBT(ly, K, ps, t, diag=None):
    if len(t['cen']) != K['m']:
        return False
    if not tubeCheckT(ly, K['FP'], K['FO'], K['JP'], K['JO'], t['cen'], t['rad'], t['Y'], ps, t['seed'], diag):
        return False
    if not RB.nzB(ly, t['cen'], t['rad'], K['nzI']):
        return False
    if not killBT(ly, K['KP'], K['KO'], t['cen'], t['rad'], ps, t['seed'], t['atoms']):
        return False
    return keyBT(ly, K['YP'], K['YO'], t['cen'], t['rad'], ps, t['seed'], t['keys'])


# ---------------------------------------------------------------------------------------------------------------
# compact records

def natR_dec(x):
    L = x % 128
    y = x >> 7
    return y % (1 << L), y >> L


def natR_enc(v):
    """(bits, nbits) of the natR form of v"""
    L = v.bit_length()
    assert L < 128
    return L | (v << 7), 7 + L


def kept_of(ly):
    return B.keptIdx(2 * ly.d + 1, ly.n, ly.d, 1)


def digits_of(ly, x):
    """balanced base-2^s digits of the Int x: dict slot -> digit (nonzero only)"""
    s = ly.s
    half = 1 << (s - 1)
    full = 1 << s
    out = {}
    j = 0
    while x != 0:
        d = x % full
        if d >= half:
            d -= full
        if d != 0:
            out[j] = d
        x = (x - d) >> s
        j += 1
    return out


def enc_comp(ly, kept, x):
    """component stream of the packed Int x (digits must lie on kept slots)"""
    dg = digits_of(ly, x)
    pos = {j: t for t, j in enumerate(kept)}
    for j in dg:
        if j not in pos:
            raise ValueError('digit outside the kept slots: slot %d' % j)
    coefs = [0] * len(kept)
    for j, d in dg.items():
        coefs[pos[j]] = d
    c = 0
    for t in range(len(coefs)):
        if coefs[t] != 0:
            c = t + 1
    mx = max([abs(v) for v in coefs[:c]] + [0])
    w = max(1, (mx.bit_length() + 1) if mx > 0 else 1)
    while not all(-(1 << (w - 1)) <= v < (1 << (w - 1)) for v in coefs[:c]):
        w += 1
    assert w < 128
    nb, nn = natR_enc(c)
    x_out = w | (nb << 7)
    sh = 7 + nn
    off = 1 << (w - 1)
    for t in range(c):
        x_out |= (coefs[t] + off) << (sh + w * t)
    return x_out


def dec_comp(ly, kept, x):
    """mirror of PTMCore1.compD"""
    w = x % 128
    c, rest = natR_dec(x >> 7)
    js = kept[:c]
    if ly.s % 8 or not js:
        acc = 0
        for j in js:
            acc += (rest % (1 << w)) << (ly.s * j)
            rest >>= w
        return acc - (B.slots(ly.s, js, 1 << (w - 1)) if w >= 1 else 0)
    size = ly.s // 8                                       # the same by places of whole bytes
    a, b = bytearray(size * (max(js) + 1)), bytearray(size * (max(js) + 1))
    for t, j in enumerate(js):
        a[size * j:size * (j + 1)] = ((rest >> (w * t)) % (1 << w)).to_bytes(size, 'little')
        b[size * j:size * (j + 1)] = ((1 << w) >> 1).to_bytes(size, 'little')
    return int.from_bytes(a, 'little') - int.from_bytes(b, 'little')


def enc_tube(ly, t):
    kept = kept_of(ly)

    def pr(p):
        return (enc_comp(ly, kept, p[0]), enc_comp(ly, kept, p[1]))
    return {'kind': t['kind'], 'cen': [pr(p) for p in t['cen']], 'rad': list(t['rad']),
            'Y': [[pr(p) for p in row] for row in t['Y']], 'seed': [pr(p) for p in t['seed']],
            'atoms': list(t['atoms']),
            'keys': [(enc_comp(ly, kept, k[0]), enc_comp(ly, kept, k[1]), k[2], k[3]) for k in t['keys']]}


def dec_tube(ly, r):
    kept = kept_of(ly)

    def pr(p):
        return (dec_comp(ly, kept, p[0]), dec_comp(ly, kept, p[1]))
    return {'kind': r['kind'], 'cen': [pr(p) for p in r['cen']], 'rad': list(r['rad']),
            'Y': [[pr(p) for p in row] for row in r['Y']], 'seed': [pr(p) for p in r['seed']],
            'atoms': list(r['atoms']),
            'keys': [(dec_comp(ly, kept, k[0]), dec_comp(ly, kept, k[1]), k[2], k[3]) for k in r['keys']]}


def tubeBC(ly, KT, ps, r):
    K = KT[r['kind']] if r['kind'] < len(KT) else None
    if K is None:
        return False
    return tubeBT(ly, K, ps, dec_tube(ly, r))


# ---------------------------------------------------------------------------------------------------------------
# Lean emitters

def ka_lean(a):
    if a[0] == 'reNegS':
        return '.reNegS %s' % RB.ke_lean(a[1])
    if a[0] == 'ltQ':
        return '.ltQ %s %s %d %d %d' % (RB.ke_lean(a[1]), RB.ke_lean(a[2]), a[3], a[4], a[5])
    return RB.ka_lean(a)


def npair_lean(p):
    return '(%s, %s)' % (RB.nat_lean(p[0]), RB.nat_lean(p[1]))


def tubec_lean(r):
    cen = '[' + ', '.join(npair_lean(p) for p in r['cen']) + ']'
    rad = RB.natlist_lean(r['rad'])
    Y = '[' + ', '.join('[' + ', '.join(npair_lean(p) for p in row) + ']' for row in r['Y']) + ']'
    seed = '[' + ', '.join(npair_lean(p) for p in r['seed']) + ']'
    atoms = '[' + ', '.join(ka_lean(a) for a in r['atoms']) + ']'
    keys = '[' + ', '.join('(%s, %s, %s, %s)' % (RB.nat_lean(k[0]), RB.nat_lean(k[1]), RB.nat_lean(k[2]),
                                                  RB.nat_lean(k[3])) for k in r['keys']) + ']'
    return '⟨%d, %s, %s, %s, %s, %s, %s⟩' % (r['kind'], cen, rad, Y, seed, atoms, keys)


if __name__ == '__main__':
    import random
    rng = random.Random(1)
    for (n, d) in [(2, 6), (3, 4), (3, 8)]:
        ly = B.Lay(n, d, 60, 184)
        kept = kept_of(ly)
        for _ in range(5):
            x = 0
            for j in kept[:rng.randint(0, len(kept))]:
                x += rng.randint(-(1 << 70), 1 << 70) << (ly.s * j)
            assert dec_comp(ly, kept, enc_comp(ly, kept, x)) == x
        print('roundtrip ok', n, d, 'NK', len(kept))
