#!/usr/bin/env python3
""
import json
import math
import sys
sys.path.insert(0, '/pair-lift-kit/src/s26/ext_nh')
import hotm_exact_v1 as H  # noqa: E402

P = '/pair-lift-kit/src/s26/'
RUN2 = json.load(open(P + 'eng/r5t/r5t_run2_kc_prog_v1.json'))
REG2 = json.loads(open(P + 'eng/r5t/r5t_run2_kc_regs_v1.txt').read())
RUN3 = json.load(open(P + 'eng/r5t/r5t_tail_kc_prog_v2.json'))
REG3 = json.loads(open(P + 'eng/r5t/r5t_tail_kc_regs_v2.txt').read())
TZ = json.load(open(P + 'eng/r5t/tztail_v1_e1leaf1_copy.json'))
PIN = json.load(open(P + 'py/pintail_v2.json'))
ONE = H.ONE
S = H.S

# ---------------- run 1: the front (instruction list on the nv = 15 env; register numbers = list positions)
FRONT = []


def ins(*x):
    FRONT.append(list(x))
    return len(FRONT) - 1


rho2, rho3, s, a2, e, d35, r12, r13, r23, om, omb = [ins('v', k) for k in (0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11)]
d12 = ins('m', e, r12)
d13 = ins('m', d35, r13)
ed = ins('m', e, d35)
d23 = ins('m', ed, r23)
s2 = ins('m', s, s)
t = ins('m', s2, s)
one = ins('d', 1, 0, 0)
iu = ins('d', 0, 1, 0)
zero = ins('d', 0, 0, 0)
it = ins('m', iu, t)
c1 = ins('a', one, it)
c2 = ins('s', one, it)
ic2 = ins('i', c2)
u = ins('m', c2, rho2)
u2 = ins('m', u, a2)
Pp = ins('a', c1, u2)
ir3 = ins('i', rho3)
w1 = ins('m', Pp, ir3)
w2 = ins('m', w1, ic2)
a3 = ins('n', w2)
AA = ins('m', a2, a2)
CC = ins('m', a3, a3)
e2 = ins('m', e, e)
E3 = ins('m', e2, e)
f2 = ins('m', d35, d35)
F3 = ins('m', f2, d35)
c12a = ins('m', d12, d12)
c12 = ins('m', c12a, d12)
c13a = ins('m', d13, d13)
c13 = ins('m', c13a, d13)
c23a = ins('m', d23, d23)
c23 = ins('m', c23a, d23)
Am1 = ins('s', AA, one)
t1 = ins('m', c12, Am1)
Cm1 = ins('s', CC, one)
t2 = ins('m', c13, Cm1)
CmA = ins('s', CC, AA)
t3 = ins('m', c23, CmA)
t12 = ins('s', t1, t2)
Nc = ins('a', t12, t3)
Dc = ins('s', E3, F3)
iNc = ins('i', Nc)
lamP = ins('m', Dc, iNc)
iDc = ins('i', Dc)
opr = ins('a', one, s2)
rw = ins('m', s2, om)
oprw = ins('a', one, rw)
fq = ins('m', opr, oprw)
is2 = ins('i', s2)
fw = ins('m', fq, is2)
alw = ins('r', fw)
# R5c0t input slot -> front register (scales 9..11 are appended per box)
IN2 = {0: rho2, 1: rho3, 2: a2, 3: e, 4: d35, 5: d12, 6: d13, 7: d23, 8: s, 12: zero, 13: lamP, 14: iDc, 15: zero, 16: zero, 17: c1,
       18: c2, 19: ic2, 20: zero, 21: one, 22: one, 23: one}


def evalk(prog, B, env):
    """hotm_exact_v1.slp_values_k with exact 'd' for e > S when the constant is an exact multiple"""
    fixed = []
    for x in prog:
        if x[0] == 'd' and x[3] > S:
            sh = x[3] - S
            if x[1] % (1 << sh) or x[2] % (1 << sh):
                raise H.GuardFail('dyadic constant not exact at scale 2^S')
            fixed.append(['c_exact', x[1] >> sh, x[2] >> sh])
        else:
            fixed.append(x)
    V = [None] * len(fixed)
    for r, x in enumerate(fixed):
      try:
        if x[0] == 'c_exact':
            V[r] = H.c_const(B, x[1], x[2])
        else:
            t_ = x[0]
            if t_ == 'v':
                V[r] = env[x[1]]
            elif t_ == 'c':
                V[r] = H.c_const(B, x[1] * ONE, x[2] * ONE)
            elif t_ == 'a':
                V[r] = H.c_add(V[x[1]], V[x[2]])
            elif t_ == 's':
                V[r] = H.c_sub(V[x[1]], V[x[2]])
            elif t_ == 'm':
                V[r] = H.c_mul(B, V[x[1]], V[x[2]])
            elif t_ == 'n':
                V[r] = H.c_neg(V[x[1]])
            elif t_ == 'k':
                V[r] = H.c_kmul(V[x[1]], x[2], x[3])
            elif t_ == 'p':
                acc = V[x[1]]
                for _ in range(x[2] - 1):
                    acc = H.c_mul(B, acc, V[x[1]])
                V[r] = acc
            elif t_ == 'd':
                V[r] = H.c_dyadic(B, x[1], x[2], x[3])
            elif t_ == 'i':
                V[r] = H.c_inv(B, V[x[1]])
            elif t_ == 'j':
                V[r] = H.c_conj(V[x[1]])
            elif t_ == 'r':
                V[r] = H.c_sqrt(B, V[x[1]])
            else:
                raise ValueError(t_)
      except H.GuardFail as ex:
        raise H.GuardFail('%s at instruction %d %s' % (ex, r, x))
    return V


def rbound(T):
    """(centre, radius) of a real TM over q in [-1,1]^k, in units of 2^S"""
    c, e_ = T
    return c[0], sum(abs(v) for v in c[1:]) + e_


def atom_ok(V3, a):
    slot, kind = a // 4, a % 4
    z = V3[REG3[slot]]
    c, rad = rbound(z[0] if kind < 2 else z[1])
    if kind in (0, 2):
        return c - rad > 0, (c - rad) / max(rad, 1)
    return c + rad < 0, (-c - rad) / max(rad, 1)


def formula(V3, f):
    best = None
    for cl in f:
        res = [atom_ok(V3, a) for a in cl]
        okc = all(ok for ok, _ in res)
        m = min(mg for _, mg in res)
        if okc and (best is None or m > best):
            best = m
    return best


def const_tm(B, num_exp2):
    """exact positive dyadic 2^k as a TM at scale 2^S (k >= -S)"""
    k = num_exp2
    if k + S < 0:
        raise H.GuardFail('scale below 2^-S')
    return H.c_const(B, 1 << (k + S), 0)


def log2abs(T):
    a, b = T[0][0][0], T[1][0][0]
    v = math.hypot(a, b) / ONE
    return math.log2(v) if v > 0 else 0.0


CASES = {'z0+': ('tz', range(0, 8)), 'z0-': ('tz', range(8, 16)), 'z1+': ('pin', range(0, 8)), 'z1-': ('pin', range(8, 16)),
         'z2+': ('pin', range(16, 24)), 'z2-': ('pin', range(24, 32))}


def twin(B, env15, scales=None, debug=False):
    out = {}
    stage = 'run1'
    try:
        stage = 'run1'
        V1 = evalk(FRONT, B, env15)
        stage = 'run2'
        env2 = [V1[IN2[k]] if k in IN2 else None for k in range(24)]
        if scales is None:
            for k in (9, 10, 11):
                env2[k] = H.c_const(B, ONE, 0)
            # KG scales (R5c0t inputs 21..23, they cancel in KG): bring the KG denominator v84 to O(1) (fixed-point TM precision)
            V2p = evalk(RUN2[:REG2[84] + 1], B, env2)
            kg = -round(log2abs(V2p[REG2[84]]) / 3)
            for k in (21, 22, 23):
                env2[k] = const_tm(B, kg)
            V2u = evalk(RUN2, B, env2)
            lK, lA, lB, l5 = (log2abs(V2u[REG2[k]]) for k in (86, 91, 92, 54))
            scales = (-round(lK), -round(max(lA, lB)), -round(l5), kg)
            tune = True
        else:
            tune = False

        def runs23(e1, e2_, e3, kg):
            for k in (21, 22, 23):
                env2[k] = const_tm(B, kg)
            env2[9], env2[10], env2[11] = const_tm(B, e1), const_tm(B, e2_), const_tm(B, e3)
            V2 = evalk(RUN2, B, env2)
            mu_exp = 3 * e1 + 3 * e2_ - 4 * e3          # mu = s1^3 s2^3 / s3^4 = 1 / lambda (pin tail v2 input 12)
            env3 = [H.c_const(B, 0, 0)] * 94
            env3 = list(env3)
            env3[2], env3[8], env3[9], env3[10], env3[11] = V1[a2], V1[s], V1[om], V1[omb], V1[alw]
            env3[12] = const_tm(B, mu_exp) if mu_exp >= -S else ((H.r_const(B, 0)[0], 1), H.r_const(B, 0))   # mu < 2^-64: [0 +- ulp]
            env3[86], env3[91], env3[92], env3[54] = V2[REG2[94]], V2[REG2[95]], V2[REG2[96]], V2[REG2[97]]
            return evalk(RUN3, B, env3)

        e1, e2_, e3, kg = scales
        stage = 'run2/3'
        V3 = runs23(e1, e2_, e3, kg)
        if tune:
            # second pass: put the core magnitude (1 / OmG^2 ...) into s1 so that the pin / TZ b registers are O(1)
            lb = log2abs(V3[REG3[PIN['cases'][0]['bs']]])
            e1 = e1 - round(lb)
            scales = (e1, e2_, e3, kg)
            V3 = runs23(e1, e2_, e3, kg)
    except H.GuardFail as ex:
        return {'error': 'GuardFail in %s: %s' % (stage, ex)}
    for cn, (kind, labs) in CASES.items():
        atoms = TZ['atoms'] if kind == 'tz' else PIN['atoms']
        margins, fails = [], []
        for li in labs:
            m = formula(V3, atoms[li])
            if m is None:
                fails.append(li)
            else:
                margins.append(m)
        ok = not fails
        out[cn] = dict(ok=ok, kind=('TZ' if kind == 'tz' else 'PIN') if ok else 'NONE',
                       margin=(math.log10(min(margins)) if ok and min(margins) > 0 else None), fail_labels=fails)
    out['scales'] = list(scales)
    if debug:
        out['_V3'] = V3
    return out


def record_env(rec, monos, B, lift):
    ""
    from fractions import Fraction  # noqa: F401
    env = H.par_env(B, rec['box']['pc'], rec['box']['h'])
    env.append(H.c_const(B, 0, 0))
    Bc = H.Basis(3, max(sum(m) for m in monos))
    idx = {tuple(m): i for i, m in enumerate(Bc.monos)}
    for j in range(6):
        cr = [0] * Bc.nm
        ci = [0] * Bc.nm
        for mi, m in enumerate(monos):
            cr[idx[tuple(m)]] = int(rec['centre'][j][0][mi])
            ci[idx[tuple(m)]] = int(rec['centre'][j][1][mi])
        zr = H.r_trunc(Bc, B, (cr, int(rec['radii']['rR'][j])))
        zi = H.r_trunc(Bc, B, (ci, int(rec['radii']['rI'][j])))
        if lift == 'B' and j in (3, 4, 5):
            zr, zi = H.r_neg(zr), H.r_neg(zi)
        env.append((zr, zi))
    w3re, w3im = -(ONE >> 1), int(round(math.sqrt(3) / 2 * ONE))
    env.append(((H.r_const(B, w3re)[0], 2), (H.r_const(B, w3im)[0], 2)))
    env.append(((H.r_const(B, w3re)[0], 2), (H.r_const(B, -w3im)[0], 2)))
    env += [H.c_const(B, ONE, 0)] * 3
    return env


def restrict_real(Bc, B, T, mids, wids):
    """compose a real TM over q in [-1,1]^3 with q_t = mids_t + wids_t q'_t (Fractions, |mid| + wid <= 1); kept at order B.g,
    rounding and the dropped degrees go into the remainder (all in units of 2^S)"""
    from fractions import Fraction as Fr
    from math import comb
    c, e_ = T
    acc = {}
    for i, a in enumerate(Bc.monos):
        if c[i] == 0:
            continue
        terms = {(): Fr(c[i])}
        for tvar in range(3):
            new = {}
            for key, v in terms.items():
                for j in range(a[tvar] + 1):
                    cf = comb(a[tvar], j) * mids[tvar] ** (a[tvar] - j) * wids[tvar] ** j
                    if cf == 0:
                        continue
                    k2 = key + (j,)
                    new[k2] = new.get(k2, Fr(0)) + v * cf
            terms = new
        for key, v in terms.items():
            acc[key] = acc.get(key, Fr(0)) + v
    idx = {tuple(m): i for i, m in enumerate(B.monos)}
    out = [0] * B.nm
    err = Fr(e_)
    for key, v in acc.items():
        if key in idx:
            q = int(v // 1) if v >= 0 else -int((-v) // 1)
            out[idx[key]] = q
            err += abs(v - q)
        else:
            err += abs(v)
    return (out, int(err) + 1)


def record_env_sub(rec, monos, B, lift, mids, wids):
    """env of the sub-box q = mids + wids q' (parameters exact, unknown TMs restricted, radii kept)"""
    pc, h = rec['box']['pc'], rec['box']['h']
    env = []
    for tv in range(3):
        cpc = pc[tv] + h[tv] * mids[tv]
        chh = h[tv] * wids[tv]
        cc = [0] * B.nm
        cc[0] = int(cpc)
        cc[B.unit[tv]] = int(chh)
        er = 0 if (cpc.denominator == 1 and chh.denominator == 1) else 2   # off-grid sub-box: rounded parameter TM + 2 ulp
        env.append(((cc, er), H.r_const(B, 0)))
    env.append(H.c_const(B, 0, 0))
    Bc = H.Basis(3, max(sum(m) for m in monos))
    pos = {tuple(m): i for i, m in enumerate(Bc.monos)}
    for j in range(6):
        cr = [0] * Bc.nm
        ci = [0] * Bc.nm
        for mi, m in enumerate(monos):
            cr[pos[tuple(m)]] = int(rec['centre'][j][0][mi])
            ci[pos[tuple(m)]] = int(rec['centre'][j][1][mi])
        zr = restrict_real(Bc, B, (cr, int(rec['radii']['rR'][j])), mids, wids)
        zi = restrict_real(Bc, B, (ci, int(rec['radii']['rI'][j])), mids, wids)
        if lift == 'B' and j in (3, 4, 5):
            zr, zi = H.r_neg(zr), H.r_neg(zi)
        env.append((zr, zi))
    w3re, w3im = -(ONE >> 1), int(round(math.sqrt(3) / 2 * ONE))
    env.append(((H.r_const(B, w3re)[0], 2), (H.r_const(B, w3im)[0], 2)))
    env.append(((H.r_const(B, w3re)[0], 2), (H.r_const(B, -w3im)[0], 2)))
    env += [H.c_const(B, ONE, 0)] * 3
    return env


if __name__ == '__main__':
    lines = open(sys.argv[1]).read().splitlines()
    hdr = json.loads(lines[0])
    rec = json.loads(lines[1 + int(sys.argv[2])])
    g = int(sys.argv[4]) if len(sys.argv) > 4 else 3
    B = H.Basis(3, g)
    monos = [tuple(m) for m in hdr['centre_monos']]
    ns = int(sys.argv[5]) if len(sys.argv) > 5 else 1     # split the s range into ns dyadic pieces (rho ranges kept)
    from fractions import Fraction as Fr
    for k in range(ns):
        mids = [Fr(0), Fr(0), Fr(2 * k + 1 - ns, ns)]
        wids = [Fr(1), Fr(1), Fr(1, ns)]
        env = record_env_sub(rec, monos, B, sys.argv[3], mids, wids)
        res = twin(B, env)
        summ = res.get('error') or ' '.join('%s:%s' % (c, 'P' if res[c]['ok'] else 'F%d' % len(res[c]['fail_labels'])) for c in CASES)
        print('s-piece %d/%d  q2 in [%s, %s]: %s  scales %s' % (k, ns, mids[2] - wids[2], mids[2] + wids[2], summ, res.get('scales')), flush=True)
