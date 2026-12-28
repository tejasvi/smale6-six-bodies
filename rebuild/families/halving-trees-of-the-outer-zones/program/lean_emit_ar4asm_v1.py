"""Prints the joins ARA4."""
import sys, os


def ibox(r):
    U = 1 << 32
    f = lambda v: int(round(v * U))
    return [(f((r[2 * i] + r[2 * i + 1]) / 2), f((r[2 * i + 1] - r[2 * i]) / 2)) for i in range(6)]


def annroot(k, j):
    return [15.0 + k, 16.0 + k, 4.0 * j, 4.0 * j + 4, -64.0, 64.0, 0.0, 64.0, -32.0, 32.0, -32.0, 32.0]


def arout_exact(box, tc, code):
    U = 1 << 32
    (C0, H0), (C1, H1), (C2, H2), (C3, H3), (C4, H4), (C5, H5) = box
    x2lo = max(0, C0 - H0); x2hi = max(0, C0 + H0)
    if code == 0:
        return (C1 - H1 >= 4 * (C0 + H0)) if tc else (C1 - H1 >= 5 * (C0 + H0))
    if code == 1:
        return (36 * (C1 + H1) < C0 - H0) if tc else (36 * (C1 + H1) < 37 * (C0 - H0))
    def loA(c, h):
        return max(0, abs(c) - h)
    if code == 2:
        F = 17 * U
        return F * F <= loA(C4, H4) ** 2 + loA(C5, H5) ** 2
    if code == 3:
        return 16 * ((abs(C2) + H2) ** 2 + (abs(C3) + H3) ** 2) < x2lo * x2lo
    if code == 4:
        return x2hi * x2hi <= 4 * (loA(C2, H2) ** 2 + loA(C3, H3) ** 2)
    if code == 5:
        A = abs(C2 - C0) + H2 + H0; B = abs(C3) + H3
        return 4 * (A * A + B * B) <= x2lo * x2lo
    return False


def cell_ok(k, j):
    b = ibox(annroot(k, j))
    return not any(arout_exact(b, False, c) for c in range(6))


def main():
    root = sys.argv[1]; K = int(sys.argv[2])
    d = os.path.join(root, 'H4BH1', 'ARA4'); os.makedirs(d, exist_ok=True)
    oks = []
    for k in range(K):
        imps = ['import H4BH1.AR4AsmV1']; ents = []
        for j in range(64):
            if cell_ok(k, j):
                assert j < 40, (k, j)
                oks.append((k, j))
                imps.append('import H4BH1.AR4.C%d_%d.Cell' % (k, j))
                ents.append('fun _ => H4BH1.AR4.C%d_%d.Cell.cell' % (k, j))
            else:
                ents.append('fun h => absurd h (by decide)')
        nest = 'trivial'
        for e in reversed(ents):
            nest = '⟨%s, %s⟩' % (e, nest)
        L = imps + ['', 'set_option maxRecDepth 100000', '', 'namespace H4BH1.ARA4.K%d' % k, '',
                    'open HE4B H4BH1.AR4AsmV1', '', 'theorem tab : Tab %d 64 := %s' % (64 * k, nest), '',
                    'end H4BH1.ARA4.K%d' % k, '']
        open(os.path.join(d, 'K%d.lean' % k), 'w').write('\n'.join(L))
    names = ['H4BH1.ARA4.K%d.tab' % k for k in range(K)]
    expr = names[-1]; n_rest = 64
    for i in range(K - 2, -1, -1):
        expr = '(tab_append 64 %d %d %s %s)' % (64 * i, n_rest, names[i], expr)
        n_rest += 64
    L = ['import H4BH1.ARA4.K%d' % k for k in range(K)] + [
        '', 'set_option maxRecDepth 100000', '', 'namespace H4BH1.ARA4.Final', '', 'open HE4B H4BH1.AR4AsmV1', '',
        'theorem ar4ZC : H4BH1.FarAnnCV1.W2AnnZPropC 15 %d (1 / 4) (1 / 2) := by' % (15 + K),
        '  have h := ar4C_of_tab %d (by norm_num) %s' % (K, expr),
        '  have e : (15 : ℝ) + ((%d : ℕ) : ℝ) = %d := by norm_num' % (K, 15 + K),
        '  rw [e] at h', '  exact h', '',
        'end H4BH1.ARA4.Final', '', '#print axioms H4BH1.ARA4.Final.ar4ZC', '']
    open(os.path.join(d, 'Final.lean'), 'w').write('\n'.join(L))
    if len(sys.argv) > 3:
        with open(sys.argv[3], 'w') as fh:
            for t in oks:
                fh.write('%d %d\n' % t)
    print('wrote %s: %d column modules, %d OK cells, Final.lean' % (d, K, len(oks)))


if __name__ == '__main__':
    main()
