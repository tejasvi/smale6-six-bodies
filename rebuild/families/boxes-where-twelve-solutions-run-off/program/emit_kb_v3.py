"""writes the table of key boxes of one box from its record"""
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ptm_gen_mm_v2 as G
import ptmc1_rb_v2 as RB2
B = G.B
COLK = [0, 1, 13, 14, 15]
GR = 1 << 20


def unj(x):
    if isinstance(x, str):
        try:
            return int(x, 0)
        except ValueError:
            return x
    if isinstance(x, list):
        return [unj(y) for y in x]
    return x


def key_boxes(P, root, nc):
    m = re.match(r'LAY_n(\d+)d(\d+)s(\d+)$', P['layout'])
    ly = B.Lay(int(m.group(1)), int(m.group(2)), 60, int(m.group(3)))
    kept = RB2.kept_of(ly)
    out = []
    for e in P['roots'][root]['tubes']:
        row = []
        ncr = nc if nc != 'P' else (4 if len(e['rec']['keys']) >= 15 else 2)
        for a in range(ncr):
            q = unj(e['rec']['keys'][COLK[a]])
            re_, im_ = RB2.dec_comp(ly, kept, q[0]), RB2.dec_comp(ly, kept, q[1])
            assert q[2] < ly.HALF
            r0, i0 = B.dig0(ly, re_), B.dig0(ly, im_)
            cr = B.l1N(ly, re_) + B.l1N(ly, im_) + q[3] - abs(r0) - abs(i0)
            row.append(((r0 - cr) // GR * GR, -((-(r0 + cr)) // GR) * GR, (i0 - cr) // GR * GR, -((-(i0 + cr)) // GR) * GR))
        out.append(row)
    return out


def disj(a, b):
    return a[1] < b[0] or b[1] < a[0] or a[3] < b[2] or b[3] < a[2]


def cross(TA, TB, cols):
    return [(i, j) for i, x in enumerate(TA) for j, y in enumerate(TB) if not any(a < len(x) and disj(x[a], y[a]) for a in cols)]


def main():
    rj, root, pfx, mod, tab, tabmod, lay, nc, outdir = sys.argv[1:10]
    nc = nc if nc == 'P' else int(nc)
    P = json.load(open(rj))
    T = key_boxes(P, root, nc)
    K = len(T)
    path = os.path.join(outdir, mod + 'KbV1.lean')
    ns = '%s.D3PTMT.%s' % (pfx, mod)
    s = 'import %s.%sRecV1\nimport %s\nimport %s\n\n' % (pfx, mod, 'SPSP2.D3PTMJoinSsV3' if nc == 'P' else 'SPSP2.D3PTMJoinPM3TV1', tabmod)
    s += 'set_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'
    s += '/-! # %s.%sKbV1 (spsplane2 gen/emit_kb_v1.py): key-box table (%s columns) of the %d tubes of root %s of %s -/\n\n' % (
        pfx, mod, nc, K, root, os.path.basename(rj))
    s += 'namespace %s\n\nopen PTM PTMCore1 SPSP1.D3PTM SPSP2.D3PTMNP%s\n\n' % (ns, ' SPSP2.D3PTMSsK' if nc == 'P' else '')
    s += 'def KB : List (List JBox) := [\n  ' + ',\n  '.join('[' + ', '.join('⟨%d, %d, %d, %d⟩' % b for b in r) + ']' for r in T) + ']\n\n'
    for i in range(K):
        if nc == 'P':
            s += 'theorem kb_%d : kbRow2B %s R %s.xdT %d (KB.getD %d []) = true := by decide +kernel\n\n' % (i, lay, tab, i, i)
        else:
            s += 'theorem kb_%d : kbRowB %s R %s.xdT %d %d (KB.getD %d []) = true := by decide +kernel\n\n' % (i, lay, tab, nc, i, i)
    s += 'theorem hlenKb : R.length = %d := by decide +kernel\n\n' % K
    if nc == 'P':
        s += 'theorem kb_ok : kb2B %s R %s.xdT KB = true :=\n  kb2B_of_rows (by decide +kernel) (fun i hi => match i, hi with\n' % (lay, tab)
    else:
        s += 'theorem kb_ok : kbB %s R %s.xdT %d KB = true :=\n  kbB_of_rows (by decide +kernel) (fun i hi => match i, hi with\n' % (lay, tab, nc)
    for i in range(K):
        s += '    | %d, _ => kb_%d\n' % (i, i)
    s += '    | n + %d, h => absurd h (by rw [hlenKb]; omega))\n\nend %s\n\n#print axioms %s.kb_ok\n' % (K, ns, ns)
    with open(path, 'x') as f:
        f.write(s)
    print('WROTE', path, 'rows', K, 'cols', nc, len(s))


if __name__ == '__main__':
    main()
