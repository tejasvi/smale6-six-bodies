#!/usr/bin/env python3
""
import json
import os
import re
import sys
import time
from fractions import Fraction

sys.path.insert(0, '/pair-lift-kit/src/s17/mixk/py')
sys.path.insert(0, '/pair-lift-kit/src/s18/mixtm/py')
import mixtm4_twin_v1 as T  # noqa: E402
import mixcore_twin_v4 as C  # noqa: E402
import mixcheckE_twin_v1 as E  # noqa: E402
import mixfact_twin_v1 as F  # noqa: E402
import mixcert_io_v1 as IO  # noqa: E402
import leanprog_v1 as LP  # noqa: E402
import mixkins_twin_v1 as KI  # noqa: E402

sys.set_int_max_str_digits(0)

MIXHOTM = '/pair-lift-kit/src/s22/lean/MixHoTM/'
EBF_SRC = '/pair-lift-kit/src/s09/lean/src/EBF/'
EBLAB_PY = '/pair-lift-kit/src/s10/py/'
S1R_SRC = '/pair-lift-kit/src/s08/data/ebf_s1r/'
SC_BITS = 80

# ---------------------------------------------------------------- KIns parsing (Lean text -> twin tuples)

_BASE = {'var': 'v', 'cst': 'c', 'cstD': 'd', 'add': 'a', 'sub': 's', 'mul': 'm', 'neg': 'n', 'kmul': 'k', 'pow': 'p'}
_KTAG = {'inv': 'i', 'cnj': 'j', 'sqrt': 'r'}


def _arg_val(tok, n0):
    tok = tok.strip()
    if tok.startswith('(') and tok.endswith(')'):
        tok = tok[1:-1].strip()
    m = re.fullmatch(r'n0\s*\+\s*(\d+)', tok)
    if m:
        return n0 + int(m.group(1))
    if tok == 'n0':
        return n0
    return int(tok)


def _split_args(s):
    """split '(n0 + 2) 0 1' / '12 0 1' / '(-3) 4' into argument tokens"""
    out, i = [], 0
    while i < len(s):
        if s[i].isspace():
            i += 1
            continue
        if s[i] == '(':
            j = s.index(')', i)
            out.append(s[i:j + 1])
            i = j + 1
        else:
            j = i
            while j < len(s) and not s[j].isspace():
                j += 1
            out.append(s[i:j])
            i = j
    return out


def parse_kins_list(body, n0=0):
    """body = the text between [ and ] of a `List KIns` literal"""
    items = []
    depth, cur = 0, ''
    for ch in body:
        if ch == ',' and depth == 0:
            items.append(cur.strip())
            cur = ''
            continue
        if ch == '(':
            depth += 1
        elif ch == ')':
            depth -= 1
        cur += ch
    if cur.strip():
        items.append(cur.strip())
    prog = []
    for it in items:
        m = re.fullmatch(r'\.base\s*\(\.(\w+)\s*(.*)\)', it, re.S)
        if m:
            tag = _BASE[m.group(1)]
            args = [_arg_val(a, n0) for a in _split_args(m.group(2))]
            prog.append(tuple([tag] + args))
            continue
        m = re.fullmatch(r'\.(inv|cnj|sqrt)\s+(.*)', it, re.S)
        if m:
            prog.append((_KTAG[m.group(1)], _arg_val(m.group(2), n0)))
            continue
        raise ValueError('cannot parse KIns item: %r' % it)
    return prog


def _def_body(txt, name):
    m = re.search(r'^def %s\s*(?:\(n0 : ℕ\))?\s*:\s*List (?:KIns|ℕ)\s*:=\s*\[' % re.escape(name), txt, re.M)
    if not m:
        raise KeyError(name)
    i, depth = m.end(), 1
    j = i
    while depth:
        if txt[j] == '[':
            depth += 1
        elif txt[j] == ']':
            depth -= 1
        j += 1
    return txt[i:j - 1]


def load_stage1L(cls):
    core = open(EBF_SRC + 'Stage1WCoreV1.lean').read()
    lbl = open(EBF_SRC + 'Stage1WLblV1.lean').read()
    w = parse_kins_list(_def_body(core, 'stage1W_%s' % cls))
    m = re.search(r'^def stage1L_%s : List KIns := stage1W_%s \+\+ lblL (\d+)\s*$' % (cls, cls), lbl, re.M)
    n0 = int(m.group(1))
    assert n0 == len(w), (cls, n0, len(w))
    lb = parse_kins_list(_def_body(lbl, 'lblL'), n0)
    outs = [int(v) for v in _def_body(lbl, 'stage1L_%s_outs' % cls).split(',')]
    return w + lb, outs


def load_stage1R():
    ""
    import hashlib
    pin = {'Stage1RCoreV1.lean': '167995907a6233c6', 'Stage1RV1.lean': '5a11363bc10d2c89', 'Stage1WLblV1.lean': 'c14b786b6239ef50'}
    txt = {}
    for fn, sh in pin.items():
        raw = open(S1R_SRC + fn, 'rb').read()
        txt[fn] = raw.decode()
    core, lbl, s1r = txt['Stage1RCoreV1.lean'], txt['Stage1WLblV1.lean'], txt['Stage1RV1.lean']
    w = parse_kins_list(_def_body(core, 'stage1Wr_mix1'))
    m = re.search(r'^def stage1R : List KIns := stage1Wr_mix1 \+\+ lblL (\d+)\s*$', s1r, re.M)
    n0 = int(m.group(1))
    assert n0 == len(w) == 101, (n0, len(w))
    lb = parse_kins_list(_def_body(lbl, 'lblL'), n0)
    outs = [int(v) for v in _def_body(s1r, 'stage1R_outs').split(',')]
    assert len(outs) == 25 and outs[13] == 100, outs
    return w + lb, outs


# ---------------------------------------------------------------- compileProg twin (JK2KG.KC)

def compile_prog(steps):
    """-> (prog, m) with prog = inputs 24 ++ compileSteps, m[slot] = register (regOf)"""
    prog = [('v', i) for i in range(24)]
    m = {i: i for i in range(24)}

    def cce(e, nr):
        op = e[0]
        if op == 'cst':
            return [('d', int(e[1]) * 2 ** SC_BITS, 0, SC_BITS)], nr
        if op == 'craw':
            return [('d', int(e[1]), int(e[2]), SC_BITS)], nr
        if op == 'var':
            return [], m[e[1]]
        if op in ('add', 'sub', 'mul'):
            ix, rx = cce(e[1], nr)
            iy, ry = cce(e[2], nr + len(ix))
            return ix + iy + [({'add': 'a', 'sub': 's', 'mul': 'm'}[op], rx, ry)], nr + len(ix) + len(iy)
        if op == 'neg':
            ix, rx = cce(e[1], nr)
            return ix + [('n', rx)], nr + len(ix)
        if op == 'conj':
            ix, rx = cce(e[1], nr)
            return ix + [('j', rx)], nr + len(ix)
        raise ValueError(op)

    nr = 24
    for idx, s in enumerate(steps):
        n = 24 + idx
        assert s['slot'] == n
        if s['kind'] == 'ce':
            ins, r = cce(s['x'], nr)
            prog += ins
            m[n] = r
            nr += len(ins)
        elif s['kind'] == 'rcp':
            prog.append(('i', m[s['x']]))
            m[n] = nr
            nr += 1
        else:
            raise ValueError(s['kind'])
    assert len(prog) == nr
    return prog, m


# ---------------------------------------------------------------- static data per class

BRANCHES = ['z0pp', 'z0pm', 'z0mp', 'z0mm', 'z1pp', 'z1pm', 'z1mp', 'z1mm', 'z2pp', 'z2pm', 'z2mp', 'z2mm']
_STATIC = {}


def load_static(cls):

    # outputs maps; D = differences before the reciprocal); stage 1 stays the class's

    # 'Dc' may be absent -> slots62 without it, Dc None, chk_all skipped by callers, chk5 only)
    var = os.environ.get('EBTAIL_VARIANT', '')
    ver = os.environ.get('EBTAIL_VERSION', 'V1')
    key = cls + var + ver
    if key in _STATIC:
        return _STATIC[key]
    d = json.load(open(EBLAB_PY + 'ebtail_%s%s_%s.json' % (cls, var, ver)))
    prog2, m = compile_prog(d['steps'])
    outsl = d['outputs']
    br = [(outsl['Z_' + b], outsl['Y11_' + b], outsl['N10_' + b], outsl['N00_' + b], outsl['BD_' + b]) for b in BRANCHES]
    dc = outsl.get('Dc')
    slots62 = [s for x in br for s in x[:4] + (x[4],)] + ([dc] if dc is not None else []) + [outsl['msum']]
    s1, s1outs = load_stage1L(cls)
    st = dict(prog2=prog2, m=m, br=br, slots62=slots62, Dc=dc, msum=outsl['msum'], stage1L=s1,
              stage1L_outs=s1outs, json_outputs=outsl, n_steps=len(d['steps']), variant=var, version=ver)
    _STATIC[key] = st
    return st


_PROGS = {}


def mixhotm_prog(name):
    if name not in _PROGS:
        _PROGS[name] = LP.read_prog(MIXHOTM + name + '.lean')
    return _PROGS[name]


# ---------------------------------------------------------------- fronts

def kits(cfg, W):
    return [T.mk_kit(g, 64, W) for g in range(max(cfg) + 1)]


def front_fact(ct, sg, ks, Ks=None):
    """factored chart (RowsFM1 / PlainF): MixTMS.envFrontF KR KM KC hM pc h rR rI X sg ks; returns (env, KM, info)"""
    gR, gM, cdeg, ydeg = ct['cfg']
    Ks = Ks or kits(ct['cfg'], ct['W'])
    KR, KM, KC = Ks[gR], Ks[gM], Ks[cdeg]
    rprog, rout = mixhotm_prog('RowsFM1')
    pprog, pout = mixhotm_prog('PlainF')
    t0 = time.time()
    X, Y = C.newton(Ks, 3, 6, cdeg, ydeg, ct['pc'], ct['h'], ct['x0'], ct['y0'], rprog, rout)
    t1 = time.time()
    XR = E.xR(KR, KC, X)
    envK = E.envMof(KR, KM, 6, ct['pc'], ct['h'], ct['rR'], ct['rI'], XR)
    O = C.rops(KM)
    V = C.tvalues(O, envK, pprog)
    plain = [C.getD(envK, 3, T.czero)] + [C.tget(O, V, C.getD(pout, j - 1, 0)) for j in range(1, 6)]
    lifted = [T.cneg(x) if (sg and j in (3, 4, 5)) else x for j, x in enumerate(plain)]
    env = C.parEnv(KM, ct['pc'], ct['h']) + lifted + [F.ccstD(KM, C.getD(ks, i, 0), 0, 80) for i in range(3)]
    return env, KM, dict(newton_s=round(t1 - t0, 3), front_s=round(time.time() - t1, 3))


# ---------------------------------------------------------------- stage 1 + E_B program

def eb_eval(KM, env, cls):
    st = load_static(cls)
    t0 = time.time()
    regs1, flag1 = KI.kvalues(KM, env, st['stage1L'])
    O = C.rops(KM)
    env2 = [C.tget(O, regs1, r) for r in st['stage1L_outs'][:24]]
    t1 = time.time()
    regs2, flag2 = KI.kvalues(KM, env2, st['prog2'])
    t2 = time.time()
    hd = {}
    for s in st['slots62']:
        r = st['m'][s]
        hd[s] = (r,) + tuple(F.hull_data(KM, C.tget(O, regs2, r)))
    return dict(flag1=bool(flag1), flag2=bool(flag2), hd=hd, stage1_s=round(t1 - t0, 3), prog2_s=round(t2 - t1, 3),
                regs2=regs2)


# ---------------------------------------------------------------- FC2.chkR / chkAll twin (exact rationals)

def rl_hi(S, r):
    cr, ci, e, rr, ri = r
    return Fraction(abs(cr) + abs(ci), 2 ** e) + Fraction(rr + ri, 2 ** S)


def rl_lo(S, r):
    cr, ci, e, rr, ri = r
    return max(Fraction(abs(cr), 2 ** e) - Fraction(rr, 2 ** S), Fraction(abs(ci), 2 ** e) - Fraction(ri, 2 ** S))


def chkR(S, Z, Y11, N10, N00, BD, Dc, Ms, Tc, thN, thD):
    """-> (bool, ratio) with ratio = (q Y + q^2 N1 + q^3 N0) / Z.lo (pass iff all sign tests and ratio < 1)"""
    if not (Tc > 0 and thN > 0 and thD > 0):
        return False, None
    blo, dlo, mlo, zlo = rl_lo(S, BD), rl_lo(S, Dc), rl_lo(S, Ms), rl_lo(S, Z)
    if not (blo > 0 and dlo > 0 and mlo > 0):
        return False, ('BD' if blo <= 0 else 'Dc' if dlo <= 0 else 'Ms')
    tau = Fraction(thN, thD)
    q = (1 + tau * tau) / (Tc * mlo)
    lhs = q * rl_hi(S, Y11) + q * q * rl_hi(S, N10) + q ** 3 * rl_hi(S, N00)
    ok = lhs < zlo
    ratio = float(lhs / zlo) if zlo > 0 else float('inf')
    return ok, ratio


def chk_all(cls, hd, S, Tc, thN, thD):
    st = load_static(cls)
    if st['Dc'] is None:
        return None, [(b, None, 'no Dc output') for b in BRANCHES]
    lit = lambda s: hd[s][1:]
    res = []
    for b, x in zip(BRANCHES, st['br']):
        ok, ratio = chkR(S, lit(x[0]), lit(x[1]), lit(x[2]), lit(x[3]), lit(x[4]), lit(st['Dc']), lit(st['msum']), Tc, thN, thD)
        res.append((b, ok, ratio))
    return all(r[1] for r in res), res


def rel_width(hdv):
    ""
    r, cr, ci, e, rr, ri = hdv
    c = abs(complex(cr, ci)) / 2 ** e
    return (max(rr, ri) / 2 ** e) / c if c > 0 else float('inf')




def chk5(S, Z, Y11, N10, N00, Ms, Tc, thN, thD):
    """pass iff T, thN, thD > 0, lo(msum) > 0 and q hi(Y11) + q^2 hi(N10) + q^3 hi(N00) < lo(Z), q = (1 + tau^2) / (T lo(msum))"""
    if not (Tc > 0 and thN > 0 and thD > 0):
        return False, None
    mlo, zlo = rl_lo(S, Ms), rl_lo(S, Z)
    if not mlo > 0:
        return False, 'Ms'
    tau = Fraction(thN, thD)
    q = (1 + tau * tau) / (Tc * mlo)
    lhs = q * rl_hi(S, Y11) + q * q * rl_hi(S, N10) + q ** 3 * rl_hi(S, N00)
    return lhs < zlo, (float(lhs / zlo) if zlo > 0 else float('inf'))


def chk5_all(cls, hd, S, Tc, thN, thD):
    st = load_static(cls)
    lit = lambda s: hd[s][1:]
    res = []
    for b, x in zip(BRANCHES, st['br']):
        ok, ratio = chk5(S, lit(x[0]), lit(x[1]), lit(x[2]), lit(x[3]), lit(st['msum']), Tc, thN, thD)
        res.append((b, ok, ratio))
    return all(r[1] for r in res), res
