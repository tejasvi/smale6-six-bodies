"""r5c0_hull_twin_v1.py:
mixk/sem/MixTMRecGlueV1.lean.

r5c0_hull(rec, g=5, W=160, prog=None) -> dict(ok, flag, hulls, why)
  rec: cls ('mix1' / 'mix2' / 'mix3'), pc, h (3 ints at 2^80; 2^(80-64) must divide them), P (6 coefficient tensors,
       P[j][i][k][l] = (re, im) at 2^80, monomial q0^i q1^k q2^l), rad (6 ints at 2^80, |Re|, |Im| radius of z_j around the
       centre), ks (3 ints, KG scales at 2^80), sg (True = the -d lift).
  env (kit order g, S 64, width W): 0..2 plin80 parameters, 3..8 encP(P_j) + caddErr(ceil(rad_j / 2^16)), 9..11 ks_i / 2^80.
  prog: default = r5c0_kins_v1.build(cls, sig, None) (= mixk/sem/MixTMR5ProgV1 r5prog_<cls>_<own|negd>).
  outputs 50, 51, 52, 54, 86..90, 93.  ok = all reciprocal certificates passed (else the record cannot be certified as is).
NOTE: hull radii are bit-exact only for the SAME instruction sequence as the kernel program; if the kernel side switches to
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mixtm4_twin_v1 as T
import mixcore_twin_v4 as C
import mixfact_twin_v1 as F
import r5c0_kins_v1 as R5


def fdiv(c, k):
    return c // (2 ** k)          # Int.ediv by a positive power = floor


def cabs(c, k):
    return (abs(c) + 2 ** k - 1) // (2 ** k)


def enc_part(K, sel, L):
    k = 80 - K.S
    v, l1, err = 0, 0, 0
    for i, Li in enumerate(L):
        for j, Lij in enumerate(Li):
            for l, c in enumerate(Lij):
                cs = c[0] if sel else c[1]
                if i + j + l <= K.L.D:
                    d = fdiv(cs, k)
                    v += d * 2 ** (K.L.w * T.pexp(K.L, (i, j, l)))
                    l1 += abs(d)
                    err += 1
                else:
                    err += cabs(cs, k)
    return v, l1, err


def enc_pm(K, sel, L):
    v, l1, err = enc_part(K, sel, L)
    return T.PM(v, err, l1) if T.guard(K.L, l1) else T.pfail(l1 + err)


def enc_p(K, L):
    return (enc_pm(K, True, L), enc_pm(K, False, L))


def env_rec(K, rec):
    k = 80 - K.S
    for c in list(rec['pc']) + list(rec['h']):
        if c % (2 ** k) != 0:
            raise ValueError('pc / h not divisible by 2^%d' % k)
    env = [(T.plin(K, fdiv(rec['pc'][t], k), fdiv(rec['h'][t], k), t), T.pzero) for t in range(3)]
    for j in range(6):
        r = cabs(rec['rad'][j], k)
        env.append(T.caddErr(enc_p(K, rec['P'][j]), r, r))
    env += [F.ccstD(K, rec['ks'][i], 0, 80) for i in range(3)]
    return env


def r5c0_hull(rec, g=5, W=160, prog=None):
    K = T.mk_kit(g, 64, W)
    env = env_rec(K, rec)
    if prog is None:
        prog, slot, outs = R5.build(rec['cls'], -1 if rec['sg'] else 1, None)
    else:
        prog, outs = prog
    regs, flag = R5.kvalues(K, env, prog)
    sh = 80 - K.S
    hulls, HD = [], []
    for s, r in outs:
        cr, ci, e, rr, ri = F.hull_data(K, regs[r])
        HD.append((r, cr, ci, e, rr, ri))
        hulls.append((s, (cr * 2 ** (80 - e), rr * 2 ** sh), (ci * 2 ** (80 - e), ri * 2 ** sh)))
    return dict(ok=bool(flag), flag=bool(flag), hulls=hulls, HD=HD, kit=dict(g=g, W=W, S=64))


def rec_from_cert(K_C, XR_digits, pc64, h64, rR, rI, cls, sg, ks):
    """helper for producers: an MRec-shaped dict from 2^64 cert data (centre digits per unknown as {(i, j, l): (re, im)} at
    2^64): everything is shifted to 2^80; rad_j = max(rR_j, rI_j) << 16"""
    P = []
    for dj in XR_digits:
        D = max((i + j + l for (i, j, l) in dj), default=0)
        T3 = [[[(0, 0)] * (D + 1) for _ in range(D + 1)] for _ in range(D + 1)]
        for (i, j, l), (re, im) in dj.items():
            T3[i][j][l] = (re << 16, im << 16)
        P.append(T3)
    return dict(cls=cls, pc=[c << 16 for c in pc64], h=[c << 16 for c in h64], P=P,
                rad=[max(a, b) << 16 for a, b in zip(rR, rI)], ks=list(ks), sg=sg)
