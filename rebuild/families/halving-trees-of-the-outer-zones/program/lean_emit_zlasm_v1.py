"""Prints the joins ZLA of one band of x2."""
import sys, os
U = 1 << 32


def ibox(r):
    f = lambda v: int(round(v * U))
    return [(f((r[2 * i] + r[2 * i + 1]) / 2), f((r[2 * i + 1] - r[2 * i]) / 2)) for i in range(6)]


def zlroot(k, j, h3):
    return [15.0 + k / 2, 15.5 + k / 2, 4.0 * j, 4.0 * j + 4, 0.0, 80.0, 0.0, 32.0, -float(h3), 0.0, -float(h3), float(h3)]


def annout_exact(box, tc, code, PN, PD, CN, CD, RN, RD):
    (C0, H0), (C1, H1), (C2, H2), (C3, H3), (C4, H4), (C5, H5) = box
    x2hi = max(0, C0 + H0)
    if code == 0:
        return (C1 - H1 >= 4 * (C0 + H0)) if tc else (C1 - H1 >= 5 * (C0 + H0))
    if code == 1:
        return (PD * (C1 + H1) < (PN - PD) * (C0 - H0)) if tc else (PD * (C1 + H1) < PN * (C0 - H0))
    def loA(c, h):
        return max(0, abs(c) - h)
    if code == 2:
        return RN * RN * U * U <= RD * RD * (loA(C4, H4) ** 2 + loA(C5, H5) ** 2)
    if code == 3:
        A = max(0, abs(C2 - C0) - H2 - H0); B = loA(C3, H3)
        return 4 * (A * A + B * B) > x2hi * x2hi
    if code == 4:
        return CD * CD * ((abs(C4) + H4) ** 2 + (abs(C5) + H5) ** 2) < CN * CN * U * U
    if code == 5:
        return C4 - H4 > 0
    return False


def cell_ok(k, j, PN, PD, CN, CD, RN, RD, H3):
    b = ibox(zlroot(k, j, H3))
    return not any(annout_exact(b, False, c, PN, PD, CN, CD, RN, RD) for c in range(6))


def main():
    root = sys.argv[1]; a, b, PN, PD, CN, CD, RN, RD, H3 = (int(x) for x in sys.argv[2:11])
    LO, HI, RC, R = sys.argv[11:15]
    d = os.path.join(root, 'H4BH1', 'ZLA', 'B%d_%d' % (a, b)); os.makedirs(d, exist_ok=True)
    ns0 = 'H4BH1.ZLA.B%d_%d' % (a, b); PAR = '%d %d %d %d %d %d %d' % (PN, PD, CN, CD, RN, RD, H3)
    oks = []
    for k in range(a, b):
        imps = ['import H4BH1.ZLAsmV1']; ents = []
        for j in range(64):
            if cell_ok(k, j, PN, PD, CN, CD, RN, RD, H3):
                oks.append((k, j))
                imps.append('import H4BH1.ZL.C%d_%d.Cell' % (k, j))
                ents.append('fun _ => H4BH1.ZL.C%d_%d.Cell.cell' % (k, j))
            else:
                ents.append('fun h => absurd h (by decide)')
        nest = 'trivial'
        for e in reversed(ents):
            nest = '⟨%s, %s⟩' % (e, nest)
        L = imps + ['', 'set_option maxRecDepth 100000', '', 'namespace %s.K%d' % (ns0, k), '', 'open HE4B H4BH1.ZLAsmV1', '',
                    'theorem tab : Tab %s %d 64 := %s' % (PAR, 64 * k, nest), '', 'end %s.K%d' % (ns0, k), '']
        open(os.path.join(d, 'K%d.lean' % k), 'w').write('\n'.join(L))
    names = ['%s.K%d.tab' % (ns0, k) for k in range(a, b)]
    expr = names[-1]; n_rest = 64
    for i in range(len(names) - 2, -1, -1):
        expr = '(tab_append %s 64 %d %d %s %s)' % (PAR, 64 * (a + i), n_rest, names[i], expr)
        n_rest += 64
    L = ['import %s.K%d' % (ns0, k) for k in range(a, b)] + [
        '', 'set_option maxRecDepth 100000', '', 'namespace %s.Final' % ns0, '', 'open HE4B H4BH1.ZLAsmV1', '',
        'theorem zlC : H4BH1.FarZLCV1.ZO4MidW3PropCL %s %s (1 / 10) %s %s :=' % (LO, HI, RC, R),
        '  zlC_of_tab %s %d %d %s %s %s %s (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)' % (PAR, a, b, LO, HI, RC, R),
        '    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) %s' % expr, '',
        'end %s.Final' % ns0, '', '#print axioms %s.Final.zlC' % ns0, '']
    open(os.path.join(d, 'Final.lean'), 'w').write('\n'.join(L))
    if len(sys.argv) > 15:
        with open(sys.argv[15], 'w') as fh:
            for t in oks:
                fh.write('%d %d\n' % t)
    print('wrote %s: %d column modules, %d OK cells, Final.lean' % (d, b - a, len(oks)))


if __name__ == '__main__':
    main()
