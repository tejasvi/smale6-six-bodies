import os
import sys
S = os.environ['LEAF_TREE']
if S + '/d3lean/ptm' not in sys.path:
    sys.path.insert(0, S + '/d3lean/ptm')
ONE60 = 1 << 60
OUTS = [84, 86, 88, 90, 92]
COL_SLOTS = [15, 18, 21, 24, 27]
ROW_SLOTS = [83, 85, 87, 89, 91]
TEMPLATE = [('pv', 0), ('pv', 1), ('cst', 576460752303423488, 0), ('cst', 1152921504606846976, 0), ('mul', 4, 4), ('mul', 4, 1), ('sub', 3, 2), ('add', 4, 2), ('mul', 2, 1), ('mul', 7, 1), ('sub', 7, 5), ('mul', 5, 1), ('mul', 10, 1), ('pv', 3), ('pv', 4), ('K', 'c', 0), ('fv', 0), ('mul', 2, 1), ('K', 'c', 1), ('fv', 1), ('mul', 2, 1), ('K', 'c', 2), ('fv', 2), ('mul', 2, 1), ('K', 'c', 3), ('fv', 3), ('mul', 2, 1), ('K', 'c', 4), ('fv', 4), ('mul', 2, 1), ('mul', 17, 17), ('mul', 17, 17), ('mul', 15, 15), ('mul', 13, 13), ('mul', 30, 4), ('mul', 18, 3), ('mul', 27, 1), ('add', 3, 1), ('mul', 7, 1), ('mul', 19, 6), ('mul', 28, 1), ('mul', 11, 1), ('add', 4, 1), ('mul', 20, 20), ('sub', 14, 41), ('mul', 2, 1), ('sub', 14, 16), ('mul', 2, 1), ('sub', 1, 18), ('mul', 23, 23), ('sub', 19, 47), ('mul', 2, 1), ('sub', 19, 21), ('mul', 2, 1), ('sub', 1, 23), ('mul', 26, 26), ('sub', 25, 26), ('mul', 2, 1), ('mul', 28, 25), ('mul', 28, 27), ('sub', 2, 1), ('mul', 4, 1), ('mul', 32, 31), ('sub', 2, 1), ('mul', 34, 34), ('mul', 34, 34), ('mul', 43, 23), ('mul', 50, 1), ('sub', 4, 36), ('mul', 2, 1), ('mul', 44, 21), ('mul', 51, 1), ('sub', 7, 39), ('mul', 2, 1), ('sub', 5, 1), ('mul', 46, 20), ('mul', 59, 1), ('mul', 57, 1), ('mul', 45, 14), ('mul', 47, 14), ('sub', 2, 1), ('mul', 4, 1), ('sub', 8, 1), ('K', 'r', 0), ('mul', 42, 1), ('K', 'r', 1), ('mul', 38, 1), ('K', 'r', 2), ('mul', 34, 1), ('K', 'r', 3), ('mul', 27, 1), ('K', 'r', 4), ('mul', 10, 1)]

def k2(e, ONE=ONE60):
    assert -60 <= e <= 200, 'scale exponent out of range'
    return ONE << e if e >= 0 else ONE >> -e

def single_prog(rexp, cexp, ONE=ONE60):
    assert len(rexp) == 5 and len(cexp) == 5 and (ONE == ONE60)
    out = []
    for t in TEMPLATE:
        if t[0] == 'K':
            e = rexp[t[2]] if t[1] == 'r' else cexp[t[2]]
            out.append(('cst', k2(e, ONE), 0))
        else:
            out.append(t)
    return (out, list(OUTS))

def single_jac(rexp, cexp, ONE=ONE60):
    import ptm_diff_v1 as DF
    prog, outs = single_prog(rexp, cexp, ONE)
    Jp, ents = DF.diffp(ONE, 5, prog)
    return (Jp, DF.jac_out(ents, outs, 5))

def masked(prog):
    return [('cst', 'K') if t[0] == 'cst' else tuple(t) for t in prog]

def selftest():
    a, _ = single_prog([18, 4, 5, 14, 8], [0, 0, 5, 3, 8])
    b, _ = single_prog([-3, -2, -2, 11, 2], [0, 0, 0, 0, 0])
    assert masked(a) == masked(b) and len(a) == 93 and (sum((1 for t in a if t[0] == 'mul')) == 53)
    return True
