import lean_exact_check_v3 as LX
import lean_exact_check_tm5_v2 as T5
import os
os.environ['OPENBLAS_NUM_THREADS'] = '1'
SC = LX.SC
fl = LX.fl
ce = LX.ce
norm1 = T5.norm1
def inv_precond_lin2_exact(d_tm2):
    a0r, a0i = d_tm2[0][0]
    n2 = a0r * a0r + a0i * a0i
    if n2 == 0:
        return ((SC, 0), (0, 0), (0, 0))
    sc2 = SC * SC
    q0 = (fl(a0r * sc2, n2), fl(-a0i * sc2, n2))

    def cmul(x, y):
        return (fl(x[0] * y[0] - x[1] * y[1], SC), fl(x[0] * y[1] + x[1] * y[0], SC))
    q02 = cmul(q0, q0)
    t1 = cmul(d_tm2[0][1], q02)
    t2 = cmul(d_tm2[0][2], q02)
    return (q0, (-t1[0], -t1[1]), (-t2[0], -t2[1]))
def check_genuine_kill_factored_exact(uCert, x2_2, x3_2):
    W2, W3 = (uCert[0], uCert[1])
    a = LX.tm2_mul(LX.tm2_mul(uCert[2], uCert[2]), uCert[2])
    b = LX.tm2_mul(LX.tm2_mul(uCert[3], uCert[3]), uCert[3])
    c = LX.tm2_mul(LX.tm2_mul(uCert[4], uCert[4]), uCert[4])
    d = LX.tm2_mul(LX.tm2_mul(uCert[5], uCert[5]), uCert[5])
    A = LX.tm2_add(LX.tm2_sub(LX.tm2_sub(W2, W3), x2_2), x3_2)
    iB = LX.tm2_muli(LX.tm2_sub(LX.tm2_mul(x3_2, W2), LX.tm2_mul(x2_2, W3)))
    d0 = LX.tm2_half(LX.tm2_sub(A, iB))
    d1 = LX.tm2_half(LX.tm2_add(A, iB))
    d10mN = LX.tm2_sub(LX.tm2_mul(d1, LX.tm2_subFromC(LX.C_ONE, a)), LX.tm2_mul(d0, LX.tm2_subFromC(LX.C_ONE, b)))
    d1d0 = LX.tm2_mul(d1, d0)
    n2 = LX.tm2_mul(LX.tm2_sub(W3, x3_2), d10mN)
    den2 = LX.tm2_mul(d1d0, LX.tm2_sub(b, a))
    n3 = LX.tm2_mul(LX.tm2_sub(x2_2, W2), d10mN)
    den3 = LX.tm2_mul(d1d0, LX.tm2_sub(d, c))
    q2 = inv_precond_lin2_exact(den2)
    q3 = inv_precond_lin2_exact(den3)
    qn2 = LX.tm2_mulLin(q2, n2)
    qden2 = LX.tm2_mulLin(q2, den2)
    qn3 = LX.tm2_mulLin(q3, n3)
    qden3 = LX.tm2_mulLin(q3, den3)
    P2t = LX.tm2_mul(qn2, LX.tm2_conj(qden2))
    P3t = LX.tm2_mul(qn3, LX.tm2_conj(qden3))
    p2im, p3im = (LX.tm2_encIm(P2t), LX.tm2_encIm(P3t))
    p2re, p3re = (LX.tm2_encRe(P2t), LX.tm2_encRe(P3t))
    den3Sq = LX.tm2_mul(qden3, LX.tm2_conj(qden3))
    gap = LX.tm2_encRe(LX.tm2_sub(LX.tm2_mul(P3t, LX.tm2_sub(x3_2, x2_2)), LX.tm2_sc(2, LX.tm2_mul(x2_2, den3Sq))))
    return 0 < p2im[0] or p2im[1] < 0 or 0 < p3im[0] or (p3im[1] < 0) or (p2re[1] < 0) or (p3re[1] < 0) or (0 < gap[0])
def c80_add(a, b):
    return (a[0] + b[0], a[1] + b[1])
def c80_sub(a, b):
    return (a[0] - b[0], a[1] - b[1])
def c80_scale(k, a):
    return (k * a[0], k * a[1])
def edge_poly_1d_exact(p, axis_x2: bool, fv: int, sm: int, sh: int):
    a = p[0]
    fv2 = fv * fv
    fv3 = fv2 * fv
    if axis_x2:
        q0 = c80_add(c80_add(a[0], c80_scale(fv, a[1])), c80_add(c80_scale(fv2, a[3]), c80_scale(fv3, a[6])))
        q1 = c80_add(c80_add(a[2], c80_scale(fv, a[4])), c80_scale(fv2, a[7]))
        q2 = c80_add(a[5], c80_scale(fv, a[8]))
        q3 = a[9]
    else:
        q0 = c80_add(c80_add(a[0], c80_scale(fv, a[2])), c80_add(c80_scale(fv2, a[5]), c80_scale(fv3, a[9])))
        q1 = c80_add(c80_add(a[1], c80_scale(fv, a[4])), c80_scale(fv2, a[8]))
        q2 = c80_add(a[3], c80_scale(fv, a[7]))
        q3 = a[6]

    def scC(k, c):
        return (fl(k * c[0], SC), fl(k * c[1], SC))
    sm2 = fl(sm * sm, SC)
    sm3 = fl(sm2 * sm, SC)
    sh2 = fl(sh * sh, SC)
    sh3 = fl(sh2 * sh, SC)
    c0 = c80_add(c80_add(q0, scC(sm, q1)), c80_add(scC(sm2, q2), scC(sm3, q3)))
    c1 = scC(sh, c80_add(c80_add(q1, scC(2 * sm, q2)), scC(3 * sm2, q3)))
    c2 = scC(sh2, c80_add(q2, scC(3 * sm, q3)))
    c3 = scC(sh3, q3)
    return (c0, c1, c2, c3, p[1] + 32)
def dyadic_seg_ok_exact(sm: int, sh: int) -> bool:
    sm2 = fl(sm * sm, SC)
    sm3 = fl(sm2 * sm, SC)
    sh2 = fl(sh * sh, SC)
    sh3 = fl(sh2 * sh, SC)
    return 0 < sh and abs(sm) + sh <= SC and (sm2 * SC == sm * sm) and (sm3 * SC == sm2 * sm) and (sh2 * SC == sh * sh) and (sh3 * SC == sh2 * sh)
def check_seam_edge_exact(T1, T2, axis_x2: bool, sm1: int, sh1: int, sm2: int, sh2: int) -> bool:
    if not (dyadic_seg_ok_exact(sm1, sh1) and dyadic_seg_ok_exact(sm2, sh2)):
        return False

    def check_dir(a, b, fvA, fvB, smA, shA, smB, shB):
        for i in range(7):
            a0, a1, a2, a3, ea = edge_poly_1d_exact(a['zCub'][i], axis_x2, fvA, smA, shA)
            b0, b1, b2, b3, eb = edge_poly_1d_exact(b['zCub'][i], axis_x2, fvB, smB, shB)
            diff = norm1(c80_sub(a0, b0)) + norm1(c80_sub(a1, b1)) + norm1(c80_sub(a2, b2)) + norm1(c80_sub(a3, b3)) + ea + eb
            rcA = ce(a['rCert'] * a['sc'][i], SC)
            rtB = fl(b['rTube'] * b['sc'][i], SC)
            if not diff + rcA < rtB:
                return False
        return True
    return check_dir(T1, T2, 1, -1, sm1, sh1, sm2, sh2) or check_dir(T2, T1, -1, 1, sm2, sh2, sm1, sh1)
def check_subseg_exact(T1, T2, axis_x2: bool, segLo: int, segHi: int) -> bool:
    mid = fl(segLo + segHi, 2)
    half = fl(segHi - segLo, 2)
    tc1, hw1 = (T1['x3c'], T1['hw3']) if axis_x2 else (T1['x2c'], T1['hw2'])
    tc2, hw2 = (T2['x3c'], T2['hw3']) if axis_x2 else (T2['x2c'], T2['hw2'])
    sm1 = fl((mid - tc1) * SC, hw1)
    sh1 = fl(half * SC, hw1)
    sm2 = fl((mid - tc2) * SC, hw2)
    sh2 = fl(half * SC, hw2)
    return segLo < segHi and 2 * mid == segLo + segHi and (2 * half == segHi - segLo) and (0 < hw1) and (0 < hw2) and (sm1 * hw1 == (mid - tc1) * SC) and (sh1 * hw1 == half * SC) and (sm2 * hw2 == (mid - tc2) * SC) and (sh2 * hw2 == half * SC) and check_seam_edge_exact(T1, T2, axis_x2, sm1, sh1, sm2, sh2)
def right_edge(nd):
    if nd['type'] == 'leaf':
        return [nd['tile']]
    if nd['type'] == 'splitX':
        return right_edge(nd['right'])
    return right_edge(nd['bot']) + right_edge(nd['top'])
def left_edge(nd):
    if nd['type'] == 'leaf':
        return [nd['tile']]
    if nd['type'] == 'splitX':
        return left_edge(nd['left'])
    return left_edge(nd['bot']) + left_edge(nd['top'])
def top_edge(nd):
    if nd['type'] == 'leaf':
        return [nd['tile']]
    if nd['type'] == 'splitX':
        return top_edge(nd['left']) + top_edge(nd['right'])
    return top_edge(nd['top'])
def bot_edge(nd):
    if nd['type'] == 'leaf':
        return [nd['tile']]
    if nd['type'] == 'splitX':
        return bot_edge(nd['left']) + bot_edge(nd['right'])
    return bot_edge(nd['bot'])
def check_strip_exact(ls, rs, axis_x2: bool, lo: int, hi: int) -> bool:
    i = j = 0
    cur = lo
    while i < len(ls) and j < len(rs):
        T1, T2 = (ls[i], rs[j])
        h1 = T1['x3c'] + T1['hw3'] if axis_x2 else T1['x2c'] + T1['hw2']
        h2 = T2['x3c'] + T2['hw3'] if axis_x2 else T2['x2c'] + T2['hw2']
        nxt = min(h1, h2)
        if not (cur < nxt and check_subseg_exact(T1, T2, axis_x2, cur, nxt)):
            return False
        cur = nxt
        if h1 == h2:
            i += 1
            j += 1
        elif h1 < h2:
            i += 1
        else:
            j += 1
    return i == len(ls) and j == len(rs) and (cur == hi)
def fmt_c80_ascii(c):
    return f'{{ re := {c[0]}, im := {c[1]} }}'
def fmt_tm3_ascii(p):
    a, e = p
    fs = ', '.join((f'a{k} := {fmt_c80_ascii(a[k])}' for k in range(10)))
    return f'{{ {fs}, e := {e} }}'
def fmt_lin2_ascii(L):
    return f'{{ a0 := {fmt_c80_ascii(L[0])}, a1 := {fmt_c80_ascii(L[1])}, a2 := {fmt_c80_ascii(L[2])} }}'
def fmt_row7_ascii(R):
    return '{ ' + ', '.join((f'r{j} := {fmt_lin2_ascii(R[j])}' for j in range(7))) + ' }'
def fmt_tile_ascii(T):
    z_s = '{ ' + ', '.join((f"z{i} := {fmt_tm3_ascii(T['zCub'][i])}" for i in range(7))) + ' }'
    y_s = ', '.join((f"Y{i} := {fmt_row7_ascii(T['Y'][i])}" for i in range(7)))
    sc_s = ', '.join((f"sc{i} := {T['sc'][i]}" for i in range(7)))
    return f"{{ x2c := {T['x2c']}, hw2 := {T['hw2']}, x3c := {T['x3c']}, hw3 := {T['hw3']},\n  zCub := {z_s},\n  {y_s},\n  rCert := {T['rCert']}, rTube := {T['rTube']},\n  {sc_s}, killKind := {T['killKind']} }}"
