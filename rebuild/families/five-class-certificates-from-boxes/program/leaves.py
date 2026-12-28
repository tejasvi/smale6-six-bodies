"""leaves.py DATA MODULE OUT            writes the Lean text of one module  <package>.T<task>.C<j>  or  <package>.T<task>.Tree
leaves.py DATA MODULE OUT task       writes all files of the task of this module

A task is a small tree of mass boxes: every box is cut in half along one of its three sides, and at some boxes some of the five classes are settled by a certificate
(all nonzero solutions of y_i^2 = sum z_ij m_j y_j enclosed, and at each of them g = sum of mass * y^3 is not 0 or the |y_i| are not of comparable size).  The table keeps only the tree and the classes that stand at each
box; every certificate is computed from its box (class_certificate.py, cluster_certificate.py), and so are the boxes themselves (halves of halves of the first one).

DATA/trees/<package>.txt.xz    first line:  # <form P or W> <certificates a file>
                               one line a task:  <task> <box: lo0,lo1,lo2,hi0,hi1,hi2, unit 2^-30> <tree> <forms>
  <tree>    the boxes of the tree, each before its halves, the lower half first; three hexadecimal digits a box: 4 * side + 2 * (lower half is there) + (upper half is there),
            then the classes as a number in base 3 with five digits (class 11 first): 0 not here, 1 single solutions, 2 a close pair among them
  <forms>   one letter for each file C0, C1, ..: s the first form, f the later form (lean_text.fast_form); one letter alone stands for all"""
import os, sys, lzma
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
CLS = ['11', '1w', 'w1', 'ww', 'ww2']


def read_tasks(data, package):
    with lzma.open('%s/trees/%s.txt.xz' % (data, package), 'rt') as f:
        _, form, size = f.readline().split()
        return form, int(size), {l.split(' ', 1)[0]: l.split() for l in f}


def tree_of(row):
    b = [int(x) for x in row[1].split(',')]; code = row[2]; out = []; pos = 0

    def rec(lo, hi):
        nonlocal pos
        a, c = int(code[3 * pos], 16), int(code[3 * pos + 1:3 * pos + 3], 16); pos += 1; t = a >> 2
        ok = {CLS[i]: ('', 'reg', 'cl')[c // 3 ** (4 - i) % 3] for i in range(5) if c // 3 ** (4 - i) % 3}
        me = {'id': len(out), 'lo': lo, 'hi': hi, 't': t, 'ok': ok, 'L': None, 'R': None}; out.append(me); mid = (lo[t] + hi[t]) // 2
        if a & 2: me['L'] = rec(lo, [mid if i == t else x for i, x in enumerate(hi)])
        if a & 1: me['R'] = rec([mid if i == t else x for i, x in enumerate(lo)], hi)
        return me['id']
    rec(b[:3], b[3:]); assert 3 * pos == len(code); return out


def files_of(tree, size):
    """the boxes with certificates, file by file: a file is closed when it holds at least size certificates"""
    files, cur, n = [], [], 0
    for nd in tree:
        if nd['ok']:
            cur.append(nd); n += len(nd['ok'])
            if n >= size: files.append(cur); cur, n = [], 0
    return files + ([cur] if cur else [])


def certificate_file(package, task, files, j, form):
    import mpmath, lean_text as T, cluster_certificate as cc
    mpmath.mp.dps = 60
    mod = '%s.T%s.C%d' % (package, task, j); v = '5' if form == 'P' else ''
    if form == 'P': L = ['import R1FC.ConeCovGen', 'import R1FC.Pack', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '', 'namespace %s' % mod, '',
                         'open HA1.GK L8B.F1.Iv P1CN.B4 P1CN.B4.Cert R1FC R1FC.Cov R1FC.WW2 R1FC.ConeCovGen R1FC.Pack', '']
    else: L = ['import R1FC.Cover', 'import R1FC.Pack', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '',
               '/-! # %s (r1FiveCen1 r1fc_emit_v1): Five-cover certificates, task %s chunk %d (%d nodes). -/' % (mod, task, j, len(files[j])),
               '', 'namespace %s' % mod, '', 'open HA1.GK L8B.F1.Iv P1CN.B4 P1CN.B4.Cert R1FC R1FC.Cov R1FC.Pack', '']
    for nd in files[j]:
        k, lo, hi = nd['id'], nd['lo'], nd['hi']; L.append('noncomputable def B%d : IBox := %s' % (k, T.box_lean(lo, hi)))
        for c in CLS:
            if c not in nd['ok']: continue
            if c == 'ww2' and nd['ok'][c] == 'cl': L += triple_pair(T, cc, k, lo, hi); continue
            for l in T.class_text(k, c, T.cert_data(c, lo, hi, nd['ok'][c])): L.append(l.replace('theorem n%d_%s_cls : classOK ' % (k, c), 'theorem n%d_%s_cls : classOK%s ' % (k, c, v)))
        here = [c for c in CLS if c in nd['ok']]
        L += ['noncomputable def certs%d : List (Nat × CC) := [%s]' % (k, ', '.join('(%d, n%d_%s_cc)' % (CLS.index(c), k, c) for c in here)),
              'theorem cok%d : certsOK%s B%d certs%d = true := by' % (k, v, k, k),
              '  simp only [certs%d, certsOK%s, %s, Bool.and_true]' % (k, v, ', '.join('n%d_%s_cls' % (k, c) for c in here)), '']
    return '\n'.join(L + ['end %s' % mod, '']) + '\n'


def triple_pair(T, cc, k, lo, hi):
    """class ww2 at the diagonal of three equal masses: twelve single solutions and the pair that falls together there"""
    pc = [(lo[t] + hi[t]) * cc.H49 for t in range(3)] + [cc.S3C]; h = [(hi[t] - lo[t]) * cc.H49 + 1 for t in range(3)] + [cc.S3H]
    info, Ds, Dcl = cc.ww2_cluster(pc, h); assert info['ok'] and len(Ds) == 12
    p, a, r = 'n%d_ww2' % k, 'cOm cOm2 (pcOf B%d) (hOf B%d)' % (k, k), range(12)
    L = ['noncomputable def %s_r%d : Rec :=\n  %s' % (p, i, T.rec_packed(D)) for i, D in enumerate(Ds)]
    L += ['noncomputable def %s_rs : List Rec := [%s]' % (p, ', '.join('%s_r%d' % (p, i) for i in r)), 'noncomputable def %s_cb : ClRec :=\n  %s' % (p, T.clrec_packed(Dcl)),
          'noncomputable def %s_cl : ClRec2 := ⟨%s_cb, (%d), (%d)⟩' % (p, p, Dcl['gR'], Dcl['gI']), 'noncomputable def %s_cc : CC := .cl %s_rs %s_cl' % (p, p, p)]
    for i in r: L += ['theorem %s_ok%d : recOK %s %s_r%d = true := by decide +kernel' % (p, i, a, p, i),
                      'theorem %s_dc%d : (recD %s %s_r%d).disjA (recDC %s %s_cl.base) = true := by decide +kernel' % (p, i, a, p, i, a, p)]
    L += ['theorem %s_pairs : pairsOK %s %s_rs = true := by decide +kernel' % (p, a, p), 'theorem %s_len : 12 ≤ %s_rs.length := by decide' % (p, p),
          'theorem %s_okcl : clOK2 %s %s_cl = true := by decide +kernel' % (p, a, p), 'theorem %s_cls : classOK5 4 (pcOf B%d) (hOf B%d) %s_cc = true := by' % (p, k, k, p),
          '  show (certOKCl2 %s %s_rs %s_cl && decide (12 ≤ %s_rs.length)) = true' % (a, p, p, p), '  rw [certOKCl2, certOK, %s_pairs, %s_okcl, decide_eq_true %s_len]' % (p, p, p),
          '  simp only [%s_rs, List.all_cons, List.all_nil, %s, %s, Bool.and_true, Bool.true_and]' % (p, ', '.join('%s_ok%d' % (p, i) for i in r), ', '.join('%s_dc%d' % (p, i) for i in r))]
    return L


def tree_file(package, task, tree, files, form):
    base = '%s.T%s' % (package, task); mod = base + '.Tree'; v = '5' if form == 'P' else ''; where = {nd['id']: '%s.C%d' % (base, j) for j, f in enumerate(files) for nd in f}
    box = lambda k: '%s.B%d' % (where[k], k) if k in where else 'B%d' % k
    L = ['import %s.C%d' % (base, j) for j in range(len(files))] or ['import R1FC.ConeCovGen' if form == 'P' else 'import R1FC.Cover']
    L += ['', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '']
    if form != 'P': L += ['/-! # %s (r1FiveCen1 r1fc_emit_v1): halving tree of task %s (%d nodes); t0 : treeOK B0 S0 = true. -/' % (mod, task, len(tree)), '']
    L += ['namespace %s' % mod, '', 'open HA1.GK L8B.F1.Iv P1CN.B4 P1CN.B4.Cert R1FC R1FC.Cov' + (' R1FC.ConeCovGen' if form == 'P' else ''), '']
    for nd in tree:
        if not nd['ok']: L.append('noncomputable def B%d : IBox := ⟨(%d), (%d), (%d), (%d), (%d), (%d)⟩' % (nd['id'], *nd['lo'], *nd['hi']))
    for nd in reversed(tree):
        k, t, l, r = nd['id'], nd['t'], nd['L'], nd['R']; cs = '%s.certs%d' % (where[k], k) if k in where else '[]'; a, b = 'S%d' % l if l is not None else '.nil', 'S%d' % r if r is not None else '.nil'
        rw = ['treeOK' + v, 'show posB %s = true from by decide' % box(k), '%s.cok%d' % (where[k], k) if k in where else 'show certsOK%s %s [] = true from rfl' % (v, box(k))]
        for x, y in ((l, 'halfL'), (r, 'halfR')):
            if x is not None: rw += ['show %s %s %d = %s from rfl' % (y, box(k), t, box(x)), 't%d' % x]
        L += ['noncomputable def S%d : HT := .nd %s %d %s %s' % (k, cs, t, a, b), 'theorem t%d : treeOK%s %s S%d = true := by' % (k, v, box(k), k),
              '  show treeOK%s %s (.nd %s %d %s %s) = true' % (v, box(k), cs, t, a, b), '  rw [%s]' % ', '.join(rw), '  all_goals rfl']
    return '\n'.join(L + ['', 'end %s' % mod, '', '#print axioms %s.t0' % mod]) + '\n'


def write(out, module, text):
    p = os.path.join(out, *module.split('.')) + '.lean'; os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'w', encoding='utf-8', newline='\n') as f: f.write(text)


def text_of(package, row, form, size, name):
    tree = tree_of(row); files = files_of(tree, int(row[4]) if len(row) > 4 else size)
    if name == 'Tree': return tree_file(package, row[0], tree, files, form)
    j = int(name[1:]); s = certificate_file(package, row[0], files, j, form); marks = row[3] if len(row) > 3 else 's'
    if (marks if len(marks) == 1 else marks[j]) == 'f': import lean_text; s = lean_text.fast_form(s)
    return s


def main():
    data, module, out = sys.argv[1:4]; package, t, name = module.rsplit('.', 2); form, size, rows = read_tasks(data, package); row = rows[t[1:]]
    names = ['C%d' % j for j in range(len(files_of(tree_of(row), size)))] + ['Tree'] if sys.argv[4:5] == ['task'] else [name]
    for n in names: write(out, '%s.%s.%s' % (package, t, n), text_of(package, row, form, size, n))


if __name__ == '__main__': main()
