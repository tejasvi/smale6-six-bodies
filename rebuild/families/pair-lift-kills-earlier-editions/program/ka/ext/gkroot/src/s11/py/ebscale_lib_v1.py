#!/usr/bin/env python3
""
import copy
import json
import math
import sys
sys.path.insert(0, '/pair-lift-kit/src/s26/py')
import mpmath as mp  # noqa: E402
import r5t_twin_v1 as T  # noqa: E402

H = T.H
S = H.S
ONE = H.ONE
SC = 2 ** 80
GEN = '/pair-lift-kit/src/s20/data/ebq8u/ebq8u_%s_gen.json'
_GEN_CACHE = {}


def label_signs(c):
    return dict(sa=-1 if (c // 8) % 2 else 1, sr=-1 if (c // 4) % 2 else 1, se=-1 if (c // 2) % 2 else 1, sb=-1 if c % 2 else 1)


def _subst(x, ps):
    op = x[0]
    if op == 'var':
        if x[1] < 0:
            return ps[x[1]]
        return x
    if op == 'cst':
        return x
    return [op] + [_subst(y, ps) for y in x[1:]]


def inst(c, fam='R12s', eps3=-1, sg=1):
    """instantiated steps for label c (16..47): list of dicts (slot, kind, x, name) plus meta"""
    if fam not in _GEN_CACHE:
        _GEN_CACHE[fam] = json.load(open(GEN % fam))
    g = _GEN_CACHE[fam]
    assert 16 <= c < 48
    sg_ = label_signs(c)
    zslot = 9 if c // 16 == 1 else 10
    ps = {-1: ['cst', sg_['sa'] * SC, 0], -2: ['cst', sg_['sr'] * SC, 0], -3: ['cst', sg_['se'] * SC, 0],
          -4: ['cst', sg_['sb'] * SC, 0], -5: ['var', zslot], -6: ['cst', eps3 * SC, 0], -7: ['cst', sg * SC, 0]}
    steps = []
    for st in g['steps']:
        s2 = dict(slot=st['slot'], kind=st['kind'], name=st['name'])
        if st['kind'] == 'ce':
            s2['x'] = _subst(st['x'], ps)
        elif st['kind'] == 'sqrt':
            assert st['name'] == 'sqva', st['name']
            s2['kind'] = 'ce'
            s2['x'] = ['var', 11] if zslot == 9 else ['conj', ['var', 11]]
        else:
            s2['x'] = st['x']
        steps.append(s2)
    meta = dict(outs=g['outs'], names={st['name']: st['slot'] for st in steps}, shared_to=g.get('shared_to'), n0=120,
                label=c, zslot=zslot, signs=sg_, eps3=eps3, sg=sg)
    return steps, meta


# ---------------------------------------------------------------- exact point evaluation
def ev(x, R):
    op = x[0]
    if op == 'var':
        return R[x[1]]
    if op == 'cst':
        if len(x) == 2:
            return mp.mpc(x[1])
        return mp.mpc(mp.mpf(x[1]) / SC, mp.mpf(x[2]) / SC)
    if op == 'neg':
        return -ev(x[1], R)
    if op == 'conj':
        return mp.conj(ev(x[1], R))
    if op == 'pw':
        return ev(x[2], R) / (mp.mpf(2) ** x[1])
    a, b = ev(x[1], R), ev(x[2], R)
    return a + b if op == 'add' else (a - b if op == 'sub' else a * b)


def run_pt(steps, R):
    for st in steps:
        if st['kind'] == 'ce':
            R[st['slot']] = ev(st['x'], R)
        elif st['kind'] == 'rcp':
            v = R[st['x']]
            R[st['slot']] = 1 / v if v != 0 else mp.mpc(0)
        else:
            R[st['slot']] = mp.sqrt(R[st['x']])
    return R


def l2(v):
    a = abs(v)
    return float(mp.log(a, 2)) if a > 0 else None


# ---------------------------------------------------------------- grading
def reads_of(x, acc):
    if x[0] == 'var':
        acc.add(x[1])
    elif x[0] not in ('cst',):
        for y in x[1:]:
            if isinstance(y, list) or isinstance(y, tuple):
                reads_of(y, acc)
    return acc


def _tr(x, ex):
    """graded tree and rule exponent of an original CE node"""
    op = x[0]
    if op == 'cst':
        return x, 0
    if op == 'var':
        return x, ex[x[1]]
    if op in ('neg', 'conj'):
        t, e = _tr(x[1], ex)
        return [op, t], e
    a, ea = _tr(x[1], ex)
    b, eb = _tr(x[2], ex)
    if op == 'mul':
        return ['mul', a, b], ea + eb
    m = min(ea, eb)
    if ea > m:
        a = ['pw', ea - m, a]
    if eb > m:
        b = ['pw', eb - m, b]
    return [op, a, b], m


def grade(steps, n0, ref, reads=None, ex_override=None):
    """ex table and graded steps; ref = dict slot -> mp value of the ORIGINAL program at a reference point"""
    ex = {}
    rd = set()
    for st in steps:
        if st['kind'] == 'ce':
            reads_of(st['x'], rd)
        else:
            rd.add(st['x'])
    for i in sorted(v for v in rd if v < n0):
        v = ref.get(i)
        ex[i] = -int(round(l2(v))) if (v is not None and l2(v) is not None) else 0
    if ex_override:
        ex.update(ex_override)
    gsteps = []
    shs = {}
    for st in steps:
        k = st['slot']
        if st['kind'] == 'ce':
            t, e = _tr(st['x'], ex)
            v = ref.get(k)
            sh = 0
            if v is not None and l2(v) is not None:
                sv = l2(v) + e
                sh = max(0, int(round(sv)))
            if sh:
                t = ['pw', sh, t]
            ex[k] = e - sh
            shs[k] = sh
            gsteps.append(dict(slot=k, kind='ce', x=t, name=st['name']))
        elif st['kind'] == 'rcp':
            ex[k] = -ex[st['x']]
            gsteps.append(dict(st))
        else:
            raise ValueError('sqrt in graded program: %s' % st['name'])
    return gsteps, ex, shs


# ---------------------------------------------------------------- hotm evaluation of graded programs
class HFail(Exception):
    pass


def tm_l2mag(z):
    v = (H.r_mag(z[0]) + H.r_mag(z[1])) / ONE
    return math.log2(v) if v > 0 else None


def pw_tm(B, n):
    if n <= S:
        return H.c_const(B, 1 << (S - n), 0)
    c0 = [0] * B.nm
    return ((c0, 1), (list(c0), 0))


def ev_h(B, x, R, pwc):
    op = x[0]
    if op == 'var':
        return R[x[1]]
    if op == 'cst':
        if len(x) == 2:
            return H.c_const(B, x[1] * ONE, 0)
        re, im = x[1], x[2]
        sh = 80 - S
        if re % (1 << sh) or im % (1 << sh):
            raise HFail('constant not exact at 2^-64')
        return H.c_const(B, re >> sh, im >> sh)
    if op == 'neg':
        return H.c_neg(ev_h(B, x[1], R, pwc))
    if op == 'conj':
        return H.c_conj(ev_h(B, x[1], R, pwc))
    if op == 'pw':
        n = x[1]
        if n not in pwc:
            pwc[n] = pw_tm(B, n)
        a = ev_h(B, x[2], R, pwc)
        try:
            return H.c_mul(B, pwc[n], a)
        except H.GuardFail as e:
            raise HFail('%s: pw %d operand log2 mag %s' % (e, n, tm_l2mag(a)))
    a, b = ev_h(B, x[1], R, pwc), ev_h(B, x[2], R, pwc)
    if op == 'add':
        return H.c_add(a, b)
    if op == 'sub':
        return H.c_sub(a, b)
    try:
        return H.c_mul(B, a, b)
    except H.GuardFail as e:
        raise HFail('%s: mul operands log2 mag %s x %s' % (e, tm_l2mag(a), tm_l2mag(b)))


def run_g(B, gsteps, R, only=None):
    """evaluate graded steps (in order) into R; only = set of slots to (re)evaluate (others must already be in R)"""
    pwc = {}
    for st in gsteps:
        k = st['slot']
        if only is not None and k not in only:
            continue
        try:
            if st['kind'] == 'ce':
                R[k] = ev_h(B, st['x'], R, pwc)
            else:
                R[k] = H.c_inv(B, R[st['x']])
        except (HFail, H.GuardFail) as e:
            return dict(fail_slot=k, fail_name=st['name'], fail=str(e)[:200])
    return None


def dependents(steps, roots):
    """slots of steps that (transitively) read any slot in roots"""
    dep = set(roots)
    out = set()
    for st in steps:
        rd = reads_of(st['x'], set()) if st['kind'] == 'ce' else {st['x']}
        if rd & dep:
            dep.add(st['slot'])
            out.add(st['slot'])
    return out


def rpos(z):
    """(ok, c - rad in units of rad) for Re z > 0 over the box"""
    c, rad = T.rbound(z[0])
    return c - rad > 0, (c - rad) / max(rad, 1)


def scale_tm(B, z, k):
    """2^k z for an exact power of two (k >= -S): one c_mul by the exact constant (mirrors a Lean scaling step)"""
    if k == 0:
        return z
    if k > 0:
        return H.c_mul(B, H.c_const(B, ONE << k, 0), z)
    return H.c_mul(B, H.c_const(B, ONE >> (-k), 0), z)
