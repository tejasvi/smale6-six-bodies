"""Programs whose steps are expressions ('ce') or reciprocals ('rcp').
run_pt        the values at one point (multiple precision)
grade_lean    the same program with powers of two built in, so that every number has size about 1 at the centre: exponents ex, shifts shs
compile_prog  expressions into single instructions, and the register that holds each slot
run_kins      the instructions on Taylor models; also says where the first reciprocal of a number that may be zero stands"""
import math

import mpmath as mp

import inverse as R
import straight_line as C

SC = 2 ** 80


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
        return ev(x[2], R) / mp.mpf(2) ** x[1]
    a, b = (ev(x[1], R), ev(x[2], R))
    return a + b if op == 'add' else a - b if op == 'sub' else a * b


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
    """log2 |v|, to be rounded to a whole number: ordinary numbers are enough unless it lies next to a half"""
    try:
        r = math.log2(abs(complex(v)))
        if abs(r % 1 - .5) > 1e-6: return r
    except (ValueError, OverflowError): pass
    a = abs(v)
    return float(mp.log(a, 2)) if a > 0 else None


def _cst(re, im=0):
    return ['cst', re, im]


def pw(n, e):
    if n == 0:
        return e
    q, r = divmod(n, 60)
    if r:
        e = ['mul', _cst(2 ** (80 - r)), e]
    for _ in range(q):
        e = ['mul', _cst(2 ** 20), e]
    return e


def up(k, e):
    if k == 0:
        return e
    return ['mul', _cst(2 ** (80 + k)), e]


def sc2(k, e):
    return up(k, e) if k >= 0 else pw(-k, e)


def _norm_cst(x):
    if x[0] == 'cst' and len(x) == 2:
        return _cst(x[1] * SC, 0)
    return x


def exCE(x, ex):
    op = x[0]
    if op == 'cst':
        return 0
    if op == 'var':
        return ex[x[1]]
    if op in ('neg', 'conj'):
        return exCE(x[1], ex)
    a, b = (exCE(x[1], ex), exCE(x[2], ex))
    return a + b if op == 'mul' else min(a, b)


def trCE(x, ex, ix, n0):
    op = x[0]
    if op == 'cst':
        return _norm_cst(x)
    if op == 'var':
        i = x[1]
        return sc2(ex[i] - ix.get(i, 0), ['var', i]) if i < n0 else ['var', i]
    if op in ('neg', 'conj'):
        return [op, trCE(x[1], ex, ix, n0)]
    a, b = (trCE(x[1], ex, ix, n0), trCE(x[2], ex, ix, n0))
    if op == 'mul':
        return ['mul', a, b]
    ea, eb = (exCE(x[1], ex), exCE(x[2], ex))
    m = min(ea, eb)
    return [op, pw(ea - m, a), pw(eb - m, b)]


def reads_of(x, acc):
    if x[0] == 'var':
        acc.add(x[1])
    elif x[0] != 'cst':
        for y in x[1:]:
            if isinstance(y, list):
                reads_of(y, acc)
    return acc


def grade_lean(steps, n0, ref, ix=None):
    ix = dict(ix or {})
    size = {k: l2(v) for k, v in ref.items()}
    rd = set()
    for st in steps:
        if st['kind'] == 'ce':
            reads_of(st['x'], rd)
        elif st['kind'] == 'rcp':
            rd.add(st['x'])
        else:
            raise ValueError('only ce / rcp steps (EBS1.GradeV1.wfG): %s' % st['kind'])
    ex = {}
    for i in sorted((v for v in rd if v < n0)):
        ex[i] = -int(round(size[i])) if size.get(i) is not None else 0
    gsteps, shs = ([], [])
    for st in steps:
        k = st['slot']
        if st['kind'] == 'ce':
            e = exCE(st['x'], ex)
            sh = max(0, int(round(size[k] + e))) if size.get(k) is not None else 0
            ex[k] = e - sh
            shs.append(sh)
            gsteps.append(dict(slot=k, kind='ce', x=pw(sh, trCE(st['x'], ex, ix, n0)), name=st.get('name', '')))
        else:
            i = st['x']
            ex[k] = -(ix.get(i, 0) if i < n0 else ex[i])
            shs.append(0)
            gsteps.append(dict(slot=k, kind='rcp', x=i, name=st.get('name', '')))
    hi = n0 + len(steps)
    return dict(ex=ex, shs=shs, gsteps=gsteps, exlist=[ex.get(k, 0) for k in range(hi)])


def compile_ce(m, nr, x):
    op = x[0]
    if op == 'cst':
        re, im = (x[1] * SC, 0) if len(x) == 2 else (x[1], x[2])
        return ([['d', re, im, 80]], nr)
    if op == 'var':
        return ([], m[x[1]])
    if op in ('add', 'sub', 'mul'):
        ix, rx = compile_ce(m, nr, x[1])
        iy, ry = compile_ce(m, nr + len(ix), x[2])
        return (ix + iy + [[{'add': 'a', 'sub': 's', 'mul': 'm'}[op], rx, ry]], nr + len(ix) + len(iy))
    if op in ('neg', 'conj'):
        ix, rx = compile_ce(m, nr, x[1])
        return (ix + [['n' if op == 'neg' else 'j', rx]], nr + len(ix))
    raise ValueError(op)


def compile_prog(steps, n0):
    kins = [['v', i] for i in range(n0)]
    m = {i: i for i in range(n0)}
    nr = n0
    n = n0
    for st in steps:
        if st['kind'] == 'ce':
            ins, r = compile_ce(m, nr, st['x'])
            kins += ins
            m[n] = r
            nr += len(ins)
        elif st['kind'] == 'rcp':
            kins.append(['i', m[st['x']]])
            m[n] = nr
            nr += 1
        else:
            raise ValueError('compileSteps stops at %s' % st['kind'])
        n += 1
    return (kins, m)


def base_step(O, env, regs, ins):
    t = ins[0]
    if t == 'v':
        return C.getD(env, ins[1], O.zero)
    if t == 'c':
        return O.cst(ins[1], ins[2])
    if t == 'a':
        return O.add(C.tget(O, regs, ins[1]), C.tget(O, regs, ins[2]))
    if t == 's':
        return O.sub(C.tget(O, regs, ins[1]), C.tget(O, regs, ins[2]))
    if t == 'm':
        return O.mul(C.tget(O, regs, ins[1]), C.tget(O, regs, ins[2]))
    if t == 'n':
        return O.neg(C.tget(O, regs, ins[1]))
    if t == 'k':
        return O.kmul(C.tget(O, regs, ins[1]), ins[2], ins[3])
    if t == 'p':
        A = C.tget(O, regs, ins[1])
        return O.mul(C.tpowL(O, A, C.nsub(ins[2], 2)), A)
    if t == 'd':
        return O.cstD(ins[1], ins[2], ins[3])
    raise ValueError(t)


def run_kins(K, O, envX, prog):
    regs, flag, first = ([], True, None)
    for i, x in enumerate(prog):
        tg = x[0]
        if tg == 'i':
            a = C.tget(O, regs, x[1])
            ok, r = R.recip(K, a)
            regs.append(r)
        else:
            regs.append(base_step(O, envX, regs, x))
            ok = True
        if not ok and first is None:
            first = (i, tg, x[1])
        flag = flag and ok
    return (regs, flag, first)

