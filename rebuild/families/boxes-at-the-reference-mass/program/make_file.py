# make_file.py MODULE OUT : writes the Lean text of one file RefA2Gc1.QK.* or RefA2G1.QK.* below OUT.
# data/leaves.tsv.xz, one line a file of heavy leaves: name TAB one field a leaf.  A leaf: words with a blank between them:
#   class k12 k13   Q0a, Q1 or Q0b6 with the pattern of the cube roots of 1 (disc_search.CLASSES)
#   i j path        the root square and the digits of the square below it, - for the root square itself
#   code            A, B: the kept pieces are resolved afterwards; M, N, T<n>: nothing is kept (n runs at most)
#   k groups        steps between two printed states; a number that stands in the head comment only
# data/small_texts.xz: the other files, as they are.  All long numbers of the heavy leaves come out of disc_search.py.
import lzma
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import disc_search as D

DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
OPENS = 'open RefA2cenL1 RefA2cenL1.ID RefA2cenL1.PG2 RefA2cenL1.PG3 RefA2cenL1.SL RefA2G1.PGG3 RefA2G1.SG3 RefA2G1.GB3'
OPTIONS = 'set_option autoImplicit false\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\n'
FAST = 'RefA2cenL1F.PGG3F.'
KINDS = {'RefA2Gc1': ('RefA2Gc1.QK.BaseV2', 'refA2Gc1 SegRunGF'), 'RefA2G1': ('RefA2G1.QK.BaseG1', 'refA2G1 SegRunGF1 (copy of refA2Gc1 SegRunGF)')}


def table():
    r = {}
    for l in lzma.open(os.path.join(DATA, 'leaves.tsv.xz'), 'rt', encoding='utf-8'):
        f = l.rstrip('\n').split('\t')
        r[f[0]] = f[1:]
    return r


def small():
    """the files that are kept as texts: name, text"""
    with lzma.open(os.path.join(DATA, 'small_texts.xz'), 'rt', encoding='utf-8', newline='\n') as f:
        for l in f:
            m, n = l.rstrip('\n').split('\t')
            t = f.read(int(n))
            f.read(1)
            yield m, t


def leaf(family, words):
    """the text of one leaf, and the name of its last theorem"""
    cls, k12, k13, i, j, code, path, k, groups = words.split(' ')
    i, j, k = int(i), int(j), int(k)
    digits = [] if path == '-' else [int(c) for c in path]
    pid, att = 'r' + ''.join(map(str, digits)), code in 'AB'
    n = int(code[1:]) if code[0] == 'T' else 1024
    way = (True, 1, 10, D.MAXP) if att else (code != 'N', 1, 1, n)
    s = D.Search(D.Setting(cls, int(k12), int(k13)), False, 0, D.cell(i, j, digits), *way, 16 * D.SC if code == 'B' else 15 * D.SC // 2)
    states = []
    while True:                                      # k steps at a time; what is left at the end is the last segment
        s.go(k)
        if s.end:
            break
        states.append(D.ts(s))
    m, np = len(states), len(s.kept)
    last = s.steps - k * m
    if not att and np:
        raise ValueError('kept pieces: ' + words)
    gT = '(RefA2G1.PGG3.g%s %s %s)' % (cls, k12, k13)
    lp = '[%s]' % ', '.join(map(str, digits))
    xT = '(cellXG %d %d %s)' % (i, j, lp)
    tT = '⟨true, 1, 10, MAXP⟩' if att else '⟨%s, 1, 1, %d⟩' % (D.tb(code != 'N'), n)
    pT, bud = ('(16 * SC)', 65536) if code == 'B' else ('(15 * SC / 2)', 4096)
    P = ['P_%s_%d' % (pid, q + 1) for q in range(np)]
    res = 'some [%s]' % ', '.join(P)

    def S(q):
        return 'S_%s_%d' % (pid, q) if q else '(SLS.initG %s %s)' % (gT, pT)
    ns = '%s.QK.%s%s%s.R%02d%02d' % (family, cls, k12, k13, i, j)
    t = ['/-! class %s%s%s root cell (%d, %d) heavy leaf %s (%s) at path %s: %d slave-loop steps in %d segments of %d + final %d, %d pieces in %s groups. -/' % (
        cls, k12, k13, i, j, pid, code, lp, s.steps, m, k, last, np, groups), 'namespace ' + ns, OPENS,
        'noncomputable def tq_%s : QT := %s' % (pid, '(QT.nil %s)' % tT if code[0] == 'T' else 'q' + code)]
    t += ['noncomputable def S_%s_%d : SLS := %s' % (pid, q + 1, x) for q, x in enumerate(states)]
    t += ['noncomputable def %s : Piece := %s' % (a, D.tp(p)) for a, p in zip(P, reversed(s.kept))]
    t += ['theorem seg_%s_%d : slIterG %s %s %s %d %s = Sum.inr %s :=\n  %sslIterGInr_of_fast _ _ _ _ _ _ (by decide +kernel)' % (pid, q, gT, xT, tT, k, S(q), S(q + 1), FAST) for q in range(m)]
    t.append('theorem segF_%s : slIterG %s %s %s %d %s = Sum.inl (%s) :=\n  %sslIterGInl_of_fast _ _ _ _ _ _ (by decide +kernel)' % (pid, gT, xT, tT, last, S(m), res, FAST))
    fuel = '(%d + %d)' % (last, 2 * D.MAXP + 16 - s.steps)
    for _ in range(m):
        fuel = '(%d + %s)' % (k, fuel)
    t.append('\n'.join(['theorem slv_%s : slaveG %s %s %s %s = %s := by\n  rw [slaveG_eq, show 2 * MAXP + 16 = %s from rfl]' % (pid, gT, xT, tT, pT, res, fuel)]
                       + ['  rw [slaveLoopG_seg _ _ _ _ _ %s %s seg_%s_%d]' % (S(q), S(q + 1), pid, q) for q in range(m)]
                       + ['  exact slaveLoopG_fin _ _ _ _ _ %s _ segF_%s' % (S(m), pid)]))
    every = '(by simp)'
    for q in range(np):
        t.append('theorem pc_%s_%d : resolvePieceG %s %d %s %s = some true :=\n  %sresolvePieceG_of_fast _ _ _ _ (by decide +kernel)' % (pid, q + 1, gT, bud, xT, P[q], FAST))
    for q in reversed(range(np)):
        every = '(List.forall_mem_cons.2 ⟨pc_%s_%d, %s⟩)' % (pid, q + 1, every)
    hq = 'theorem hq_%s : okAtG %s tq_%s %d %d %s = true :=\n  ' % (pid, gT, pid, i, j, lp)
    if att:
        hq += 'att_leafG %s %s %d %d %d %s [%s] (by decide) slv_%s\n    %s' % (gT, pT, bud, i, j, lp, ', '.join(P), pid, every)
    else:
        hq += 'nil_leafG %s %s %d %d %s slv_%s' % (gT, tT, i, j, lp, pid)
    return '\n\n'.join(t + [hq, 'end ' + ns]) + '\n\n', '%s.hq_%s' % (ns, pid)


def heavy(name, leaves):
    family = name.split('.')[0]
    base, first = KINDS[family]
    parts = [leaf(family, w) for w in leaves]
    return 'import %s\n\n' % base + OPTIONS + '/-! generated by %s: segmented heavy leaves of the G-class kernel wave, fastK4p1 fast-kit forms (%d leaves). -/\n\n' % (
        first, len(leaves)) + ''.join(p[0] for p in parts) + ''.join('#print axioms %s\n' % p[1] for p in parts)


def make(m):
    tab = table()
    if m in tab:
        return heavy(m, tab[m])
    for n, t in small():
        if n == m:
            return t
    raise SystemExit('not a file of this program: ' + m)


def main():
    m, out = sys.argv[1:3]
    t = make(m)
    p = os.path.join(out, *m.split('.')) + '.lean'
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'w', encoding='utf-8', newline='\n') as f:
        f.write(t)


if __name__ == '__main__':
    main()
