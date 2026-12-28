import sys
A1_LO = 137438953472
A1_HI = 1099511627776
A1_HI_MID = 962072674304
A1_HI_CPLX = 1030792151040
S_LO = 68719476736
S_HI = 1030792151040
P_R = 1168231104512
RQ_I = 343597383680
A1HI = {'R_pos_lo': A1_HI, 'R_pos_hi': A1_HI, 'R_neg_inf': A1_HI, 'R_neg_hi': A1_HI, 'R_neg_mid': A1_HI_MID, 'Cplx_pos': A1_HI_CPLX}
CODE = {'R_pos_lo': 'RPL', 'R_pos_hi': 'RPH', 'R_neg_inf': 'RNI', 'R_neg_hi': 'RNH', 'R_neg_mid': 'RNM', 'Cplx_pos': 'CPX'}

def root_of(fam, chart):
    if fam == 'P':
        return [A1_LO, A1HI[chart], S_LO, S_HI, -P_R, P_R, -P_R if chart == 'Cplx_pos' else 0, P_R]
    if fam == 'Q':
        return [A1_LO, A1HI[chart], S_LO, S_HI, -RQ_I, RQ_I, -RQ_I, RQ_I]
    raise ValueError(fam)

def code_of(fam, chart):
    return ('Q' if fam == 'Q' else '') + CODE[chart]
CODE_INV = {}
for _c, _k in CODE.items():
    CODE_INV[_k] = ('P', _c)
    CODE_INV['Q' + _k] = ('Q', _c)
CODE_INV['HCPX'] = ('P', 'Cplx_pos')
CODE_INV['QHCPX'] = ('Q', 'Cplx_pos')
BAND_ROOT = {'HCPX': [A1_HI_CPLX, A1_HI, S_LO, S_HI, -P_R, P_R, -P_R, P_R], 'QHCPX': [A1_HI_CPLX, A1_HI, S_LO, S_HI, -RQ_I, RQ_I, -RQ_I, RQ_I]}

def root_of_code(code):
    if code in BAND_ROOT:
        return list(BAND_ROOT[code])
    fam, chart = CODE_INV[code]
    return root_of(fam, chart)

def child(b, digit):
    ax, side = (digit // 2, digit % 2)
    mid = (b[2 * ax] + b[2 * ax + 1]) // 2
    c = list(b)
    if side == 0:
        c[2 * ax + 1] = mid
    else:
        c[2 * ax] = mid
    return c

def pick_axis(root, b):
    w = [(b[2 * j + 1] - b[2 * j]) / (root[2 * j + 1] - root[2 * j]) for j in range(4)]
    m = max(w)
    return min((j for j in range(4) if w[j] == m))

def plan(fam, chart, depth, code=None):
    root = root_of_code(code) if code else root_of(fam, chart)
    out = []

    def rec(b, digits):
        if len(digits) == depth:
            out.append((''.join((str(x) for x in digits)), b))
            return
        ax = pick_axis(root, b)
        for side in (0, 1):
            rec(child(b, 2 * ax + side), digits + [2 * ax + side])
    rec(list(root), [])
    return out

def sid_of(fam, chart, path, code=None):
    return f"{code or code_of(fam, chart)}_{(path if path else 'r')}"

def parse_sid(sid):
    code, path = sid.split('_', 1)
    fam, chart = CODE_INV[code]
    return (fam, chart, [] if path == 'r' else [int(c) for c in path])

def parse_sid_code(sid):
    code, path = sid.split('_', 1)
    fam, chart = CODE_INV[code]
    return (fam, chart, code, [] if path == 'r' else [int(c) for c in path])

def box_of_path(fam, chart, digits, code=None):
    b = root_of_code(code) if code else root_of(fam, chart)
    for dg in digits:
        b = child(b, dg)
    return b
