#!/usr/bin/env python3
"""tubes.py MODULE OUT, or tubes.py --many NAMES OUT LANES (NAMES = a file with module names, or the word all): writes the Lean text of MODULE, up to ten (at the seam 64) certified tubes, to OUT/<its path>.lean.

Input is one line of data/<part>.jsonl.xz: the module, the edition of the writer, the kind of processor whose last digits it has, and for every tube its name, chart, cell, box
(centre and half widths as fractions), the root found in the middle of the box (all digits), and four degrees; a field w stands where the numbers need more than 96 bits.  From this the
certificate is made again (kit/pk2fast_v3.py): root, zeros at the nodes of the box, fitted centres, inverse, radii, exact test;
then the text (kit/emit_lean1_v2dc.py).  Edition 2 widens the box by a rounding error, so that it holds the fractions exactly; editions 3 and 4 are editions 2 and 1 in the light form."""
import io, json, lzma, os, re, runpy, sys, tempfile
from fractions import Fraction as Q
HERE = os.path.dirname(os.path.abspath(__file__)); KIT = HERE + '/kit'; sys.path.insert(0, KIT)
CLS = {'mix1': 'Mix1', 'mx2': 'Mx2', 'mix3': 'Mix3'}
def chart(base):
    """the Lean module of a chart out of the name of its row file"""
    m = re.match(r'^rows_(mix1|mx2|mix3)_pow_([-0-9_]+?)_e_([-0-9_]+)\.py$', base)
    if m:
        g = lambda v: 'p'.join(w.replace('-', 'm') for w in v.split('_'))
        return 'ChartSX%sFE%s%sV1' % (CLS[m.group(1)], g(m.group(2)), '' if set(m.group(3).split('_')) == {'0'} else 'E' + g(m.group(3)))
    m = re.match(r'^rows_(mix1|mx2|mix3)_sx([vt])_([0-9m_]+)\.py$', base)
    if m: return 'ChartSX%s%sE%sV1' % (CLS[m.group(1)], m.group(2).upper(), m.group(3).replace('_', 'p'))
    m = re.match(r'^rows_SE25_([012])\.py$', base)
    if m: return 'ChartSE25%sV1' % ('Mx2', 'Mix1', 'Mix3')[int(m.group(1))]
    m = re.match(r'^rows_Yc([68])_T_([12])\.py$', base)
    if m: return 'ChartSYc%s%sV1' % (m.group(1), ('Mix1', 'Mix3')[int(m.group(2)) - 1])
    m = re.match(r'^rows_CS([AB])_([12])\.py$', base)
    if m: return 'ChartCS%sMix%dV1' % (m.group(1), int(m.group(2)) + 1)
    m = re.match(r'^rows_(mix1|mx2|mix3)_pole_v2_s(pp|pm|mp|mm)\.py$', base)
    if m: return 'Chart%sPoleS%sV2' % (CLS[m.group(1)], m.group(2))
    m = re.match(r'^rows_coll_mix([123])\.py$', base)
    if m: return 'ChartR0CollMix%sV1' % m.group(1)
    m = re.match(r'^rows_(mix1|mx2|mix3)_(pl|h\d+)\.py$', base); c, k = CLS[m.group(1)], m.group(2)
    return 'ChartSP1R0%s%sV1' % ('Pl' if k == 'pl' else 'H' + k[1:], c)


PAT = re.compile(r'(theorem check_row_rin : rowRinTestG \(imix (K\d+) \w+\)\.S (\w+)\s*\(ANg \(imix K\d+ \w+\) (\d+) \w+ YR.*?\(BNg \(imix (K\d+) \w+\) (\d+) \w+ YM.*?radN rinN = true) := by\s+decide \+kernel\n', re.S)
KITF = {'K5': 'PKL.Fast.kitF_K5', 'K6': 'PKL.Fast.kitF_K6', 'K8': 'PKL.Fast.kitF_K8', 'K10': 'PKL.Fast.kitF_K10', 'K12': 'PKLK.kitF_K12'}
DATA = 'ts6 tsY pcs parSt lamSt cenSt ySt radN rinN'


def light(t):
    """the light form of a text: the same names and statements; check_row_rin is proved by a faster check on the same data, two side conditions by a lemma, long numbers stand in hexadecimal"""
    sys.set_int_max_str_digits(0); imp, pos, out = set(), 0, []
    for m in PAT.finditer(t):
        kr, n, dr, km, dm = m.group(2, 3, 4, 5, 6); ch = re.findall(r'^open PK2\.(\w+)\s*$', t[:m.start()], re.M)[-1]
        imp |= {'PKL.Bridge2', 'PKLF.KitsV1', 'PKC.Ch' + ch, 'PKC.Cse%s_ok' % ch} | ({'PKLK.K12F'} if 'K12' in (kr, km) else set())
        out += [t[pos:m.start()], '/-- the fast check on the same data -/\ntheorem light_ok : PKL.Fast.rowRinF %s %s %s %s 96 %s %s PKC.Cse%s.prog2 PKC.Cse%s.out2 = true := by decide +kernel\n\n' % (kr, km, dr, dm, DATA, n, ch, ch), m.group(1),
                ' :=\n  (PKL.rowRinL_eq %s %s %s_lok %s_lok %s %s 96 %s %s PKC.Ch%s.body PKC.Ch%s.outB).symm.trans\n    (PKL.Fast.rowRinL_of_F %s %s 96 %s %s %s %s PKC.Cse%s.cse light_ok)\n' % (kr, km, kr, km, dr, dm, DATA, n, ch, ch, dr, dm, DATA, n, KITF[kr], KITF[km], ch)]
        pos = m.end()
    s = ''.join(out) + t[pos:]
    s, n1 = re.subn(r'(theorem hpcs : [^\n]*?inMF (K\d+) \(pcs\.getD i \[\]\) = true :=) by decide \+kernel', r'\1 PKLK.hpcs_of \2 pcs (by decide +kernel)', s)
    s, n2 = re.subn(r'(theorem progOK_of_b \(p : List Ins\) \(h : p\.all insOKb = true\) : ProgOK p :=) by\n(?:  [^\n]*\n)+', r'\1 PKLK.progOK_of_b p h\n', s)
    if n1 or n2: imp.add('PKLK.SideV1')
    if t.count('theorem check_row_rin') != len(out) // 4: raise RuntimeError('a check was not recognised')
    s = re.sub(r'(?<![\w.])\d{19,}', lambda m: 'nat_lit 0x%x' % int(m.group(0)), s); k = s.index('import ')
    return s[:k] + ''.join('import %s\n' % i for i in sorted(imp)) + s[k:]


KS = {}   # charts that are ready, by row file and degrees


def text(row, head):
    """the Lean text of one line of the table"""
    import pk2fast_v3 as F
    import emit_lean_v4 as E4
    F.WIDTH = row.get('w', 96); F.digits.FORM = row['s']; MEM = {}; E4.write_new = lambda p, t, *a, **k: MEM.__setitem__(str(p), t)
    mod = row['m']; av = list(sys.argv); own = {'PK2.%s%s' % (t[0], s) for t in row['t'] for s in ('', 'K', 'R', 'T')}; imp, body, bad = [], [], 0
    with tempfile.TemporaryDirectory() as tmpd:
        tmp = os.path.join(tmpd, mod + '.tsv.cert.json')   # this name stands in the comment of every tube
        for m, base, c, h, x, prm in row['t']:
            prm = tuple(prm); K = KS.get((base, prm, row['s'])) or F.Kernel(HERE + '/rows/' + base, *prm); KS[(base, prm, row['s'])] = K
            cq, hq = [Q(a) for a in c], [Q(a) for a in h]; cf = [float(a) for a in cq]; hf = [float(a) for a in hq]
            if row['e'] in (2, 3): hf = [float(b) + 2.0 ** -52 * (abs(float(a)) + float(b)) + 2.0 ** -62 for a, b in zip(cq, hq)]
            r = K.cell(cf, hf, [complex(u, v) for u, v in x], certout=True, facs=(1.3, 1.7, 1.15, 2.2), its=8)
            if r['rc'] != 0: bad += 1; continue
            with open(tmp, 'w') as o: json.dump(r['cert'], o)
            MEM.clear(); sys.argv = ['emit', tmp, chart(base), m, '/MEM']; so = sys.stdout; sys.stdout = io.StringIO()
            try: runpy.run_path(KIT + '/emit_lean1_v2dc.py', run_name='__main__')
            except SystemExit as e:
                if e.code not in (None, 0): raise RuntimeError('the text was not written: %s' % e.code)
            finally: sys.argv = av; sys.stdout = so
            std = re.search(r'def pcs : [^\n]*:= \[\[\(\(0, 0, 0\), \(-?\d+\)\), \(\(1, 0, 0\), \(-?\d+\)\)\],\s*\[\(\(0, 0, 0\), \(-?\d+\)\), \(\(0, 1, 0\), \(-?\d+\)\)\],\s*\[\(\(0, 0, 0\), \(-?\d+\)\), \(\(0, 0, 1\), \(-?\d+\)\)\]\]\n', MEM['/MEM/%s.lean' % m])
            pg = MEM['/MEM/%s.lean' % m]; a_ = pg.find('def insOKb : Ins → Bool\n'); b_ = pg.find('\nend PK2.%s' % m)
            short = 0 <= a_ < b_ and 'theorem progOK_of_b (p : List Ins)' in pg[a_:b_] and pg[a_:b_].count('theorem') == 1 and pg[a_:b_].count('def ') == 1 and 'progOK_of_b prog (by decide +kernel)' in MEM['/MEM/%sK.lean' % m]
            if short: MEM['/MEM/%s.lean' % m] = pg[:a_] + pg[b_ + 1:]
            for s in ('', 'K', 'R', 'T'):
                body.append('-- ==== %s%s ====' % (m, s))
                for q in MEM['/MEM/%s%s.lean' % (m, s)].splitlines():
                    if short and s == 'K' and q == 'theorem prog_ok : ProgOK prog := progOK_of_b prog (by decide +kernel)':
                        q = 'theorem prog_ok : ProgOK prog := PK2.ProgOKV1.progOK_of_b prog (by decide +kernel)'
                        if 'PK2.ProgOKV1' not in imp: imp.append('PK2.ProgOKV1')
                    z = re.match(r'^(theorem hpcs : .*inMF (K8|K10|K12) \(pcs\.getD i \[\]\) = true) := by decide \+kernel$', q) if s == 'K' and std else None
                    if z:
                        q = '%s := PK2.StdPcsV1.hpcs_std %s PK2.StdPcsV1.mem_%s _ _ _ _ _ _' % (z.group(1), z.group(2), z.group(2))
                        if 'PK2.StdPcsV1' not in imp: imp.append('PK2.StdPcsV1')
                    g = re.match(r'^import\s+(\S+)\s*$', q)
                    if g:
                        if g.group(1) not in own and g.group(1) not in imp: imp.append(g.group(1))
                    elif not re.match(r'^set_option\s+(autoImplicit|maxRecDepth|maxHeartbeats)\b', q): body.append(q)
    if len(row['t']) - bad == 1: body += ['#print axioms PK2.%s.tube' % body[0].split()[2]] * 4
    t = ''.join('import %s\n' % a for a in imp) + 'set_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n' + head.replace('%M', mod).replace('%C', mod.split('.')[1]) + '\n' + '\n'.join(body) + '\n'
    return light(t) if row['e'] > 2 else t


def rows(want):
    """the lines of the tables for the modules in want, or all lines if want is None"""
    for part in ('class0', 'class1', 'class2', 'seam'):
        with lzma.open('%s/../data/%s.jsonl.xz' % (HERE, part), 'rt') as f:
            for l in f:
                if want is None or l[7:l.index('"', 7)] in want: yield json.loads(l)


def write(row, outd):
    if not HEADS: HEADS.extend(json.load(open(HERE + '/../data/heads.json')))
    fn = os.path.join(outd, row['m'].replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(fn), exist_ok=True); t = text(row, HEADS[row['h']])
    with open(fn, 'w') as o: o.write(t)


HEADS = []


def many(names, outd, lanes):
    """many modules at once: LANES processes, every one gets its lines of the table by its standard input"""
    import subprocess
    want = None if names == 'all' else set(open(names).read().split()); R = list(rows(want)); lost = (want or set()) - {r['m'] for r in R}
    if lost: sys.exit('no such module: ' + ' '.join(sorted(lost)[:5]))
    R.sort(key=lambda r: (-len(r['t']), r['m'])); n = max(1, min(lanes, len(R))); one = {v: '1' for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS')}
    P = [(subprocess.Popen([sys.executable, '-B', os.path.abspath(__file__), '--lines', outd], stdin=subprocess.PIPE, text=True, env={**os.environ, **one}), R[i::n]) for i in range(n)]
    for p, K in P: p.stdin.write(''.join(json.dumps(r) + '\n' for r in K)); p.stdin.close()
    bad = sum(p.wait() != 0 for p, _ in P); print(len(R), 'modules,', len(P), 'processes,', bad, 'ended with a fault'); sys.exit(bad > 0)


def main(mod, outd):
    row = next(rows({mod}), None)
    if row is None: sys.exit('no such module: ' + mod)
    os.environ.update({v: '1' for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS')}); write(row, outd)


if __name__ == '__main__':
    if sys.argv[1] == '--many': many(sys.argv[2], sys.argv[3], int(sys.argv[4]))
    elif sys.argv[1] == '--lines':
        for line in sys.stdin.readlines(): write(json.loads(line), sys.argv[2])
    else: main(*sys.argv[1:3])
