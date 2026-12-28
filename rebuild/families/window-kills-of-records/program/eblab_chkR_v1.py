#!/usr/bin/env python3
"""eblab_chkR_v1.py:
  RL = (cr, ci, e, rr, ri): the rectangle [cr/2^e +- rr/2^S] x [ci/2^e +- ri/2^S]
  RL.hi S r = (|cr| + |ci|)/2^e + (rr + ri)/2^S          (upper bound of |v|, L1)
  RL.lo S r = max(|cr|/2^e - rr/2^S, |ci|/2^e - ri/2^S)  (lower bound of |v|, coordinatewise)
  chkR S Z Y11 N10 N00 BD Dc Ms T thN thD = 0 < T and 0 < thN and 0 < thD and 0 < lo BD and 0 < lo Dc and 0 < lo Ms and
      q hi(Y11) + q^2 hi(N10) + q^3 hi(N00) < lo(Z),   q = (1 + (thN/thD)^2) / (T lo(Ms))
(Re c, Im c, k, r_re, r_im) at S = k.  Branch b = z{0,1,2}{p,m}{p,m}; the slots per branch come from the program's outputs map
(Z_<b>, Y11_<b>, N10_<b>, N00_<b>, BD_<b>, Dc, msum).
Library use: from eblab_chkR_v1 import RL, rl_hi, rl_lo, chkR, chk_all_branches.
CLI self-test: eblab_chkR_v1.py"""
from fractions import Fraction as Fr
from collections import namedtuple

RL = namedtuple('RL', 'cr ci e rr ri')
BRANCHES = ['z%d%s%s' % (zi, a, r) for zi in (0, 1, 2) for a in ('p', 'm') for r in ('p', 'm')]


def rl_hi(S, r):
    return Fr(abs(r.cr) + abs(r.ci), 2 ** r.e) + Fr(r.rr + r.ri, 2 ** S)


def rl_lo(S, r):
    return max(Fr(abs(r.cr), 2 ** r.e) - Fr(r.rr, 2 ** S), Fr(abs(r.ci), 2 ** r.e) - Fr(r.ri, 2 ** S))


def chkR(S, Z, Y11, N10, N00, BD, Dc, Ms, T, thN, thD, detail=False):
    """the Lean `EBLab.FC2.chkR` decision, exactly; detail=True also returns (lhs, lo Z)"""
    if not (T > 0 and thN > 0 and thD > 0):
        return (False, None, None) if detail else False
    lBD, lDc, lMs = rl_lo(S, BD), rl_lo(S, Dc), rl_lo(S, Ms)
    if not (lBD > 0 and lDc > 0 and lMs > 0):
        return (False, None, None) if detail else False
    q = (1 + Fr(thN, thD) ** 2) / (T * lMs)
    lhs = q * rl_hi(S, Y11) + q ** 2 * rl_hi(S, N10) + q ** 3 * rl_hi(S, N00)
    lz = rl_lo(S, Z)
    ok = lhs < lz
    return (ok, lhs, lz) if detail else ok


def chk_all_branches(S, lits, outputs, T, thN, thD):
    """lits: slot -> RL; outputs: the program's name -> slot map.  Returns {branch: (ok, lhs/loZ as float or None)}"""
    res = {}
    for b in BRANCHES:
        ok, lhs, lz = chkR(S, lits[outputs['Z_' + b]], lits[outputs['Y11_' + b]], lits[outputs['N10_' + b]],
                           lits[outputs['N00_' + b]], lits[outputs['BD_' + b]], lits[outputs['Dc']], lits[outputs['msum']],
                           T, thN, thD, detail=True)
        res[b] = (ok, (float(lhs / lz) if (lhs is not None and lz is not None and lz > 0) else None))
    return res


if __name__ == '__main__':
    # the same self-test as the Lean `example` in FinalChkV2 (decide +kernel = true)
    ok = chkR(64, RL(1, 0, 0, 0, 0), RL(0, 0, 0, 1, 0), RL(0, 0, 0, 1, 0), RL(0, 0, 0, 1, 0), RL(1, 0, 0, 0, 0),
              RL(1, 0, 0, 0, 0), RL(1, 0, 0, 0, 0), 1000, 1, 16)
    print('self-test (Lean example is true):', ok)
