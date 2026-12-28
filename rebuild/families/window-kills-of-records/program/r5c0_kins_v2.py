"""r5c0_kins_v2.py:

('a', x, y) ('s', x, y) ('m', x, y) ('n', x) ('k', x, kr, ki) on registers, ('i', x) inverse, ('j', x) conj, ('r', x) sqrt.

  0 rho2, 1 rho3; 2..7 plain w = plainW sg false z: w0 = z0, w1 = z1, w2 = z2, w3 = sig z1 z3, w4 = sig z2 z4,
  w5 = sig z1 z2 z5 (sig = -1 for the -d lift); 13 lambda = lamNum * (1 / lamDen), lamNum = rho3 rho3 (w1^3 - w2^3),
  lamDen = w3^3 rho3^2 (w0^2 - 1) - w4^3 (pp^2 - rho3^2) + w5^3 (pp^2 - rho3^2 w0^2), pp = PP * (1 / cc);
  17 c1C, 18 c2C, 19 1 / cc; 21..23 ks_i / 2^80; unread slots (8..12, 14..16, 20) = 0.
  Class constants: mix1 PP = (1 + i t) + rho2 a2 (1 - i t), cc = 1 - i t, c1 = 1 + i t, c2 = 1 - i t, sgA = -w0;
  mix2 PP = (1 - i t) + rho2 a2 (1 + i t), cc = 1 - i t, c1 = 1 - i t, c2 = 1 + i t, sgA = -w0;
  mix3 PP = (1 + rho2 a2)(1 - i t), cc = 1 + i t, c1 = 1 - i t, c2 = 1 - i t, sgA = w0.
Outputs: hull slots 50, 51, 52, 54, 86, 87, 88, 89, 90, 93 (sem rootProg 24 V slot) and 2 (sgA cls w0)."""
import json, os, sys

R5C0 = (__import__('os').path.dirname(__import__('os').path.abspath(__file__)) + '/r5c0prog_V1.json')
OUT_SLOTS = [50, 51, 52, 54, 86, 87, 88, 89, 90, 93]


class Emit:
    def __init__(self):
        self.prog = []

    def e(self, ins):
        self.prog.append(tuple(ins))
        return len(self.prog) - 1


def build_front(cls, sig):
    """stage 1 of the two-stage form: the front end alone -> (prog, outs24) with outs24[k] = register of input slot k (k < 24),
    plus the sgA register as outs24[24] (hull slot 2); KG scales from env 9..11"""
    return build(cls, sig, None, front_only=True)


def build(cls, sig, ks, path=R5C0, front_only=False):
    """-> (prog, slotreg, outs) with outs = [(slot, reg)] for the hull slots (slot 2 -> sgA)"""
    d = json.load(open(path))
    assert d['N0'] == 24
    E = Emit()
    v = lambda i: E.e(('v', i))
    rho2, rho3, s = v(0), v(1), v(2)
    z = [v(3 + j) for j in range(6)]
    one = E.e(('c', 1, 0))
    zero = E.e(('c', 0, 0))
    t = E.e(('m', E.e(('m', s, s)), s))
    it = E.e(('k', t, 0, 1))                       # i t
    opit = E.e(('a', one, it))                     # 1 + i t
    omit = E.e(('s', one, it))                     # 1 - i t
    w0, w1, w2 = z[0], z[1], z[2]
    w3 = E.e(('m', z[1], z[3]))
    w4 = E.e(('m', z[2], z[4]))
    w5 = E.e(('m', E.e(('m', z[1], z[2])), z[5]))
    if sig < 0:
        w3, w4, w5 = E.e(('n', w3)), E.e(('n', w4)), E.e(('n', w5))
    r2a2 = E.e(('m', rho2, w0))
    if cls == 'mix1':
        PP = E.e(('a', opit, E.e(('m', r2a2, omit))))
        cc, c1, c2 = omit, opit, omit
    elif cls == 'mix2':
        PP = E.e(('a', omit, E.e(('m', r2a2, opit))))
        cc, c1, c2 = omit, omit, opit
    elif cls == 'mix3':
        PP = E.e(('m', E.e(('a', one, r2a2)), omit))
        cc, c1, c2 = opit, omit, omit
    else:
        raise ValueError(cls)
    ic = E.e(('i', cc))
    pp = E.e(('m', PP, ic))
    cube = lambda x: E.e(('m', E.e(('m', x, x)), x))
    sq = lambda x: E.e(('m', x, x))
    r3sq = sq(rho3)
    lamNum = E.e(('m', r3sq, E.e(('s', cube(w1), cube(w2)))))
    pp2 = sq(pp)
    tA = E.e(('m', E.e(('m', cube(w3), r3sq)), E.e(('s', sq(w0), one))))
    tB = E.e(('m', cube(w4), E.e(('s', pp2, r3sq))))
    tC = E.e(('m', cube(w5), E.e(('s', pp2, E.e(('m', r3sq, sq(w0)))))))
    lamDen = E.e(('a', E.e(('s', tA, tB)), tC))
    lam = E.e(('m', lamNum, E.e(('i', lamDen))))
    # KG scales: from env entries 9, 10, 11 (the record's ks_i / 2^80 as exact dyadic TMs), unless given as literals
    ksr = [v(9 + j) for j in range(3)] if ks is None else [E.e(('d', k, 0, 80)) for k in ks]

    tdum = E.e(('d', 7680, 0, 16))
    ndum = E.e(('d', 73728, 0, 16))
    slot = {0: rho2, 1: rho3, 2: w0, 3: w1, 4: w2, 5: w3, 6: w4, 7: w5, 8: tdum, 9: ndum, 13: lam, 17: c1, 18: c2, 19: ic,
            21: ksr[0], 22: ksr[1], 23: ksr[2]}
    for k in range(24):
        slot.setdefault(k, zero)
    if front_only:
        sga = E.e(('n', w0)) if cls in ('mix1', 'mix2') else w0
        return E.prog, [slot[k] for k in range(24)] + [sga]

    def tr(x):
        op = x[0]
        if op == 'var':
            return slot[x[1]]
        if op == 'cst':
            return E.e(('c', int(x[1]), 0))
        if op == 'mul':
            return E.e(('m', tr(x[1]), tr(x[2])))
        if op == 'add':
            return E.e(('a', tr(x[1]), tr(x[2])))
        if op == 'sub':
            return E.e(('s', tr(x[1]), tr(x[2])))
        if op == 'neg':
            return E.e(('n', tr(x[1])))
        raise ValueError(op)

    for st in d['steps']:
        if st['kind'] == 'ce':
            slot[st['slot']] = tr(st['x'])
        elif st['kind'] == 'rcp':
            slot[st['slot']] = E.e(('i', slot[st['x']]))
        else:
            raise ValueError(st['kind'])
    sga = E.e(('n', w0)) if cls in ('mix1', 'mix2') else w0
    outs = [(2, sga)] + [(k, slot[k]) for k in OUT_SLOTS]
    return E.prog, slot, outs


def kins_lean(x):
    t = x[0]
    lit = lambda v: str(v) if v >= 0 else '(' + str(v) + ')'
    base = {'v': lambda: '.var %d' % x[1], 'c': lambda: '.cst %s %s' % (lit(x[1]), lit(x[2])),
            'd': lambda: '.cstD %s %s %d' % (lit(x[1]), lit(x[2]), x[3]), 'a': lambda: '.add %d %d' % (x[1], x[2]),
            's': lambda: '.sub %d %d' % (x[1], x[2]), 'm': lambda: '.mul %d %d' % (x[1], x[2]),
            'n': lambda: '.neg %d' % x[1], 'k': lambda: '.kmul %d %s %s' % (x[1], lit(x[2]), lit(x[3]))}
    if t in base:
        return '.base (%s)' % base[t]()
    return {'i': '.inv %d', 'j': '.cnj %d', 'r': '.sqrt %d'}[t] % x[1]




def kvalues(K, env, prog):
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import mixtm4_twin_v1 as T
    import mixcore_twin_v4 as C
    import m9mixr_twin_v1 as R
    O = C.rops(K)
    regs, flag = [], True
    for ins in prog:
        t = ins[0]
        if t == 'i':
            a = C.tget(O, regs, ins[1])
            flag = flag and R.recipOK(K, a)
            regs.append(R.crecip(K, a))
        elif t == 'j':
            a = C.tget(O, regs, ins[1])
            regs.append((a[0], T.pneg(a[1])))
        elif t == 'r':
            raise NotImplementedError('sqrt')
        else:
            regs.append(_step(O, C, T, env, regs, ins))
    return regs, flag


def _step(O, C, T, env, regs, ins):
    t = ins[0]
    g = lambda i: C.tget(O, regs, i)
    if t == 'v':
        return C.getD(env, ins[1], O.zero)
    if t == 'c':
        return O.cst(ins[1], ins[2])
    if t == 'd':
        return O.cstD(ins[1], ins[2], ins[3])
    if t == 'a':
        return O.add(g(ins[1]), g(ins[2]))
    if t == 's':
        return O.sub(g(ins[1]), g(ins[2]))
    if t == 'm':
        return O.mul(g(ins[1]), g(ins[2]))
    if t == 'n':
        return O.neg(g(ins[1]))
    if t == 'k':
        return O.kmul(g(ins[1]), ins[2], ins[3])
    raise ValueError(t)


if __name__ == '__main__':
    for cls in ('mix1', 'mix2', 'mix3'):
        for sig in (1, -1):
            prog, slot, outs = build(cls, sig, None)
            print(cls, sig, 'instructions', len(prog), 'inv', sum(1 for x in prog if x[0] == 'i'), 'outs', outs)
