#!/usr/bin/env python3
"""kills.py: writes the files RT0A.Sg.K.* again, byte for byte: tests that over a certified leaf a quotient of two masses is never real.

    python3 kills.py one MODULE OUT            one file, at OUT/RT0A/Sg/K/...
    python3 kills.py all OUT LANES             all files
    python3 kills.py check SUMS OUT LANES      writes nothing: every text is made and its SHA-256 held against SUMS (module TAB sha256)
    python3 kills.py sums FILE OUT LANES       every text is written to a scratch file and read back; FILE: module TAB SHA-256 of the bytes read

The numbers come from the programs in printer/, which printed the files first; they stand there as they were (only paths and names in comments are taken out). This file only calls them: trees() for the trees of sub-boxes, exact_ml() for the
slope bounds, and puts the text together. The texts of the leaves that a file imports (C143L1.E4.L.*) are read from OUT; they come out of the folders named in INPUTS.tsv.

data/files.tsv.xz has a line for every file, five fields with TAB between them: the name behind RT0A.Sg.K.; the form of the proofs (A with one check of the numbers, B with a second one for wider numbers, C and D with a third way for trees, D with
large trees cut into pieces); the letter of the chart map; the leaves in runs, set.first:module.leaf*count (set = name of the root, first = number of the first leaf in its tree, module = the rest of the name of the leaf file); a mark for
every leaf: a b c d e f = the test holds over the whole leaf, kill form 0 1 2 and sign true (a b c) or false (d e f), or (form rel) = a tree of sub-boxes with this kill form and this slack of the slope bounds (m = -1)."""
import hashlib, lzma, multiprocessing, os, re, sys, tarfile, tempfile
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); NAME = 'RT0A.Sg.K.'
class Missing(Exception): pass
def stop(s): print(s, file=sys.stderr); sys.exit(3)
def lines():
    with lzma.open(HERE + '/data/files.tsv.xz', 'rt') as f: return [l.rstrip('\n') for l in f]
def parts(name):
    """cell, root and chart of a file name behind RT0A.Sg.K."""
    cell, root = re.match(r'(mx\d\w+?)\.([AP][pm]_(?:\w+?)_[0-9a-f]{8})\w*_p\d+$', name).groups(); return cell, root, re.match(r'[AP][pm]_(\w+?)_[0-9a-f]{8}$', root).group(1)
def read(line):
    """name, form, letter, list of (set, number, module, place, mark); mark: (kill form, sign) or (kill form, rel, None)"""
    name, form, let, runs, marks = line.split('\t'); cell, root, ch = parts(name); pre = 'C143L1.E4.L.%s.%s_' % (cell, root[:3] + ch); L = []
    for r in runs.split(' '):
        s, k, m, i, c = re.match(r'(\w+)\.(\d+):(\w+)\.(\d+)(?:\*(\d+))?$', r).groups(); L += [(s, int(k) + j, pre + m, int(i) + j) for j in range(int(c or 1))]
    M = [('abcdef'.index(m) % 3, m < 'd') if len(m) == 1 else (int(m[1]), -1 if m[2] == 'm' else int(m[2]), None) for m in re.findall(r'\(..\)|[a-f]', marks)]
    assert len(L) == len(M), name; return name, form, let, [l + (m,) for l, m in zip(L, M)]
def sources(tmp, out):
    """the place where the printer looks for texts: the charts out of data/, the leaves out of OUT"""
    s = tmp + '/src'; os.makedirs(s)
    with tarfile.open(HERE + '/data/charts.tar.xz') as t: t.extractall(s, filter='data') if hasattr(tarfile, 'data_filter') else t.extractall(s)
    if out and os.path.isdir(out + '/C143L1/E4/L'): os.makedirs(s + '/C143L1/E4', exist_ok=True); os.symlink(os.path.abspath(out) + '/C143L1/E4/L', s + '/C143L1/E4/L')
    return s
P = {}
def printer(src):
    """loads the programs of printer/ with the settings of the run that wrote the files"""
    if not P:
        os.environ.update(SGSRC=src + '/', SGSL='52', OPENBLAS_NUM_THREADS='1'); sys.path.insert(0, HERE + '/program/printer'); import sg_emit, sg_prod, numpy; P.update(emit=sg_emit, prod=sg_prod, np=numpy)
    return P['emit'], P['prod'], P['np']
def make(line, src):
    """the text of one file"""
    name, form, let, items = read(line); ch = parts(name)[2]; tr = [k for k, x in enumerate(items) if len(x[4]) == 3]; num = [None] * len(items); C = {}
    if tr:
        emit, prod, np = printer(src)
        for k in tr:
            m = items[k][2]
            if m not in C:
                if not os.path.exists(src + '/' + m.replace('.', '/') + '.lean'):
                    if not sample(m, src): raise Missing('the leaf file %s is not in OUT; the folders in INPUTS.tsv write it' % m)
                C[m] = prod.lmod(m)
        L = [C[items[k][2]][items[k][3]] for k in tr]; par = prod.Par(L)
        for f, rel in sorted({items[k][4][:2] for k in tr}):
            sel = [i for i, k in enumerate(tr) if items[k][4][:2] == (f, rel)]; T = prod.trees(par, ch, np.array(sel), f, maxd=40, rel=rel, pmax=10 ** 6)[0]
            for i in sel: num[tr[i]] = (emit.exact_ml(L[i], ch, rel), T[i])
    return NAME + name, text(name, form, let, items, num)
def sample(m, src):
    """only for samples/: their leaf files lie in data/"""
    p = m.replace('.', '/') + '.lean'
    try:
        with tarfile.open(HERE + '/data/leaves_of_samples.tar.xz') as t: d = t.extractfile(p).read()
    except (KeyError, FileNotFoundError): return False
    if os.path.islink(src + '/C143L1/E4/L'): os.unlink(src + '/C143L1/E4/L')
    os.makedirs(os.path.dirname(src + '/' + p), exist_ok=True); open(src + '/' + p, 'wb').write(d); return True
HEAD = 'set_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option Elab.async false\n'
def text(name, form, let, items, numbers):
    cell, root, ch = parts(name); mod = NAME + name; CH = 'C143L1.E3.ChR.%s.chart%s' % (ch, let); F = 'C143L1.E3.Ch.%s.F' % ch
    t = 'import C143L1.RefineV2\nimport RT0A.P384.RefV1\n' + ('' if form == 'A' else 'import RT0A.P512.RefV1\n') + 'import RT0A.Sg.Ch.%s\n' % ch + ('import RT0A.Sg.RefNdV1\n' if form == 'D' else '') + ''.join('import %s\n' % m for m in sorted({x[2] for x in items})) + '\n' + HEAD
    t += '\n/-! # %s (regT0a, generated by py/sg_emit.py): %d certified leaves of C143L1.E4.Rt.%s.%s without real masses; kill in product form (RT0A.Sg), packed checks (RT0A.P384) -/\n\nnamespace %s\n\nopen HA1.GK HA1.GK.TM2 C143L1\n\n' % (mod, len(items), cell, root, mod)
    if any(numbers): t += 'theorem vb : RT0A.P384.vbC %s = true := by decide +kernel\n' % F + ('' if form == 'A' else 'theorem vb5 : RT0A.P512.vbC %s = true := by decide +kernel\n' % F) + '\n'
    for (s, k, m, i, mark), num in zip(items, numbers):
        id_ = '%s_%d' % (s, k); D = '(DofP 3 6 %s.W %s (%s.Ps.getD %d 0))' % (m, F, m, i); K = 'RT0A.Sg.Ch.%s.kill%d_chart%s' % (ch, mark[0], let)
        if num is None:
            sg = 'true' if mark[1] else 'false'; t += 'theorem kk_%s : C147LB.posTc %s (%s.kce %s) = true := ' % (id_, D, K, sg) + ('RT0A.P384.posTc_of_posG _ _ (by decide +kernel)\n' if form == 'A' else 'by\n  first\n  | exact RT0A.P384.posTc_of_posG _ _ (by decide +kernel)\n  | exact RT0A.P512.posTc_of_posG _ _ (by decide +kernel)\n')
            pr = 'leaf_dead %s %s R _ _ h %s kk_%s' % (CH, K, sg, id_)
        else:
            emit = P['emit']; Ml, T = num; W = emit.width(T); t += 'noncomputable def Ml_%s : List (List Int) := [%s]\n' % (id_, ', '.join('[' + ', '.join(map(str, r)) + ']' for r in Ml))
            st = 'theorem kk_%s : mlitOK %s (mlOf Ml_%s) = true ∧ RefTree2 %s %d (mlOf Ml_%s) %s.kce (fun t => %s.pc t - %s.h t) (fun t => %s.pc t + %s.h t) T_%s :=' % (id_, D, id_, D, W, id_, K, D, D, D, D, id_)
            if form == 'D' and emit.ncount(T) > 40:
                emit.CUT = 40; tx, term, prf = emit.split_tree(id_, T, W, D, K); t += tx + 'theorem ml_%s : mlitOK %s (mlOf Ml_%s) = true := by\n  first\n  | exact RT0A.P384.mlitOK_of_V _ vb _ (by decide +kernel)\n  | exact RT0A.P512.mlitOK_of_V _ vb5 _ (by decide +kernel)\n  | decide +kernel\n' % (id_, D, id_)
                t += 'noncomputable def T_%s : RT2 := %s\n' % (id_, term) + st + '\n  ⟨ml_%s, %s⟩\n' % (id_, prf)
            else:
                t += 'noncomputable def T_%s : RT2 := %s\n' % (id_, emit.treetxt(T, W)) + st + ('\n  RT0A.P384.refined_of_G _ vb _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)\n' if form == 'A' else ' by\n  first\n  | exact RT0A.P384.refined_of_G _ vb _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)\n  | exact RT0A.P512.refined_of_G _ vb5 _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)\n'
                    + ('' if form == 'B' else '  | exact ⟨by decide +kernel, RT0A.P384.refTree2_of_G _ rfl _ _ _ _ _ _ (by decide +kernel)⟩\n'))
            pr = 'leaf_deadE2 %s %s R _ _ h (.refine %d Ml_%s T_%s) kk_%s' % (CH, K, W, id_, id_, id_)
        t += 'theorem dead_%s (R : Fin 5 → CRect) (h : LeafOKV %s R %s (%s.cbOf %d)) :\n    ∀ b ∈ leafImgV %s %s (%s.cbOf %d), b.Rel → (b.bm5 / b.bm1).im ≠ 0 :=\n  %s\n' % (id_, CH, D, m, i, CH, D, m, i, pr)
    return t + '\nend %s\n' % mod
def put(out, m, t): p = out + '/' + m.replace('.', '/') + '.lean'; os.makedirs(os.path.dirname(p), exist_ok=True); q = '%s.%d.part' % (p, os.getpid()); open(q, 'w', encoding='utf-8').write(t); os.replace(q, p)
def job(a):
    line, src, out, want, tmp = a; m = NAME + line.split('\t', 1)[0]
    try: m, t = make(line, src)
    except Missing as e: return m, '', str(e)
    except Exception as e: return m, '', repr(e)[:200]
    if tmp: p = '%s/%d.lean' % (tmp, os.getpid()); open(p, 'w', encoding='utf-8').write(t); h = hashlib.sha256(open(p, 'rb').read()).hexdigest()
    else: h = hashlib.sha256(t.encode()).hexdigest()
    if out: put(out, m, t)
    return m, h, '' if want is None or want == h else 'another sum'
def main(v):
    if len(v) < 4 or (v[1], len(v)) not in (('one', 4), ('all', 4), ('check', 5), ('sums', 5)): sys.exit(__doc__)
    if not all(' ' + f in open('/proc/cpuinfo').read() for f in ('avx512f', 'avx512bw', 'avx512dq', 'avx512vl')): stop('needs a processor with AVX-512: the last digits of numpy.linalg.solve depend on it (README.md)')
    with tempfile.TemporaryDirectory() as tmp:
        if v[1] == 'one':
            line = next((l for l in lines() if NAME + l.split('\t', 1)[0] == v[2]), None) or sys.exit('not in the tables of this folder: ' + v[2])
            try: put(v[3], *make(line, sources(tmp, v[3])))
            except Missing as e: stop(str(e))
            return
        out, lanes = (v[2], v[3]) if v[1] == 'all' else (v[3], v[4]); want = dict(l.split()[:2] for l in open(v[2])) if v[1] == 'check' else {}; o = open(v[2], 'w') if v[1] == 'sums' else None; n = 0; bad = []; src = sources(tmp, out)
        L = sorted(lines(), key=lambda l: -l.count('(')); T = ((l, src, out if v[1] == 'all' else None, want.get(NAME + l.split('\t', 1)[0], '') if v[1] == 'check' else None, tmp if o else None) for l in L)
        with multiprocessing.get_context('spawn').Pool(int(lanes)) as po:
            for m, h, e in po.imap_unordered(job, T, 2):
                n += 1
                if e: bad.append((m, e)); print(m, e, flush=True) if len(bad) < 20 else None
                elif o: o.write('%s\t%s\n' % (m, h))
                if n % 1000 == 0: print('texts', n, 'with a fault', len(bad), flush=True)
        if o: o.close()
        print('texts', n, 'with a fault', len(bad)); print('WHOLE' if n and not bad else 'NOT WHOLE'); sys.exit(0 if n and not bad else 1)
if __name__ == '__main__': main(sys.argv)
