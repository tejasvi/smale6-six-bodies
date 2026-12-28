"""make.py MODULE OUT [PROCESSES]
Writes the Lean text of MODULE below OUT, and with it all texts of the same part (a part is written in one run).

data/parts.tsv           part, two settings of the numeric library, writer: plain | holes | own
                         (holes: boxes that a joint leaves out come from the line of the group or from the common table data/holes.tsv; own: from the line alone)
data/second_setting.tsv  part, two other settings, numbers of the certificate files that were written with them (the part was written on two kinds of processors)
data/lines.tsv.zst       part, one group of boxes
data/not_compiled.tsv    part, numbers of the certificate files that were written and never compiled: they are left out, and the joints are cut to the groups whose files all were
data/compiled_later.tsv  part, numbers of the files that were compiled in a second try: the first joint is cut without them, the groups that they complete stand in a joint of their own, ..x
data/not_used.tsv        part, a joint that this program writes and that the proof does not use: it is left out
data/parts_by_cell.tsv   parts whose joints are written in the form U0LN.CU, with the boxes of the cell for every group
data/holes_of_a_cell.tsv cell, boxes to leave out (for these parts)
data/sums.tsv.zst        part, L | C | CU, the first 8 digits of the SHA-256 of every file, in the order of the names

Code 0: all files of the part have the sums of this table. Code 3: files were written, but with other digits; one sentence says so."""
import hashlib, os, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data')
module, out = sys.argv[1], sys.argv[2]
processes = sys.argv[3] if len(sys.argv) > 3 else str(min(32, os.cpu_count() or 1))
name = re.fullmatch(r'U0LN\.(L|C|CU)\.(.+)_\d+x?', module)
if not name: sys.exit('not a module of this family: ' + module)
part = name.group(2)


def row(table):
    for line in open(os.path.join(DATA, table)):
        a = line.rstrip('\n').split('\t')
        if a[0] == part: return a[1:]
    return None


def numbers(table, column=0):
    r = row(table); s = set()
    for x in r[column].split(',') if r else []:
        b = x.split('-'); s.update(range(int(b[0]), int(b[-1]) + 1))
    return s


def packed(table):
    p = subprocess.Popen(['zstd', '-dcq', '--long=27', os.path.join(DATA, table)], stdout=subprocess.PIPE, text=True)
    for line in p.stdout:
        q, _, r = line.partition('\t')
        if q == part: yield r
    if p.wait(): sys.exit('data/%s could not be read to its end' % table)


def run(program, *words, **more):
    subprocess.run([sys.executable, os.path.join(HERE, program)] + list(words), check=True, **more)


setting = row('parts.tsv')
if setting is None: sys.exit('no such part: ' + part)
kernel, cache, writer = setting
written = {}
with tempfile.TemporaryDirectory() as t:
    lines = os.path.join(t, part + '.jsonl')
    with open(lines, 'w') as o:
        for r in packed('lines.tsv.zst'): o.write(r)
    env = dict(os.environ, OPENBLAS_CORETYPE=kernel, OPENBLAS_L2_SIZE=cache, OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', TAY_ENGINE='2,3,3',
               GEN_LEAN=os.path.join(HERE, 'engine', 'gen_lean_v17.py'), HKILL=os.path.join(HERE, 'engine', 'half_planes.py'))
    env.pop('HOLES', None)
    if env.get('NO_AVX512') and kernel == 'SkylakeX':            # this processor cannot run these kernels: the library chooses, the last digits are others, and the end of this program says so
        env.pop('OPENBLAS_CORETYPE'); env.pop('OPENBLAS_L2_SIZE')
    if writer == 'holes': env['HOLES'] = os.path.join(DATA, 'holes.tsv')
    src = os.path.join(t, 'src'); joints = os.path.join(src, 'U0LN', 'C')
    write = lambda to: run('writer_plain.py' if writer == 'plain' else 'writer_holes.py', 'N' if writer == 'plain' else 'H', to, 'U0LN', part, '8', '50', processes, lines, env=env)
    write(src)
    second = row('second_setting.tsv')
    if second is not None:
        env.update(OPENBLAS_CORETYPE=second[0], OPENBLAS_L2_SIZE=second[1]); other = os.path.join(t, 'other'); write(other)
        for n in numbers('second_setting.tsv', 2):
            f = os.path.join('U0LN', 'L', '%s_%04d.lean' % (part, n)); os.replace(os.path.join(other, f), os.path.join(src, f))
    gone, later = numbers('not_compiled.tsv'), numbers('compiled_later.tsv')
    number = lambda m: int(m.rsplit('_', 1)[1])
    if gone or later:
        files = [m.strip() for m in open(os.path.join(src, part + '.light.txt')) if m.strip()]
        os.makedirs(os.path.join(t, 'pack'))
        with open(os.path.join(t, 'pack', part + '.RC.tsv'), 'w') as o:
            for m in files: o.write('%s\t%s\t0\n' % (m, 'NO' if number(m) in gone or number(m) in later else 'OK'))
        run('cut_joints.py', t, part)
        if later:
            with open(os.path.join(t, 'later.txt'), 'w') as o:
                for m in files:
                    if number(m) in later: o.write(m + '\n')
            run('joints_of_later_files.py', t, part, os.path.join(t, 'later.txt'))
        shutil.rmtree(joints); os.rename(os.path.join(t, 'srcF', 'U0LN', 'C'), joints)
        if later:
            x = os.path.join(t, 'srcX', 'U0LN', 'C')
            for f in os.listdir(x): shutil.move(os.path.join(x, f), os.path.join(joints, f))
        for n in gone:
            f = os.path.join(src, 'U0LN', 'L', '%s_%04d.lean' % (part, n))
            if os.path.exists(f): os.remove(f)
    unused = row('not_used.tsv')
    if unused: os.remove(os.path.join(joints, unused[0] + '.lean'))
    if row('parts_by_cell.tsv') is not None:
        run('joints_by_cell.py', os.path.join(DATA, 'holes_of_a_cell.tsv'), os.path.join(DATA, 'holes.tsv'), os.path.join(src, 'U0LN', 'CU'), *[os.path.join(joints, f) for f in sorted(os.listdir(joints))])
        shutil.rmtree(joints)
    for d, _, fs in os.walk(os.path.join(src, 'U0LN')):
        for f in sorted(fs):
            with open(os.path.join(d, f), 'rb') as h: written.setdefault(os.path.basename(d), []).append(hashlib.sha256(h.read()).hexdigest()[:8])
            to = os.path.join(out, os.path.relpath(d, src)); os.makedirs(to, exist_ok=True)
            new = os.path.join(to, '.%s.part%d' % (f, os.getpid())); shutil.copyfile(os.path.join(d, f), new); os.replace(new, os.path.join(to, f))
if not os.path.exists(os.path.join(out, *module.split('.')) + '.lean'): sys.exit('the run did not write ' + module)
expected = {kind: re.findall('.{8}', sums) for kind, sums in (r.split() for r in packed('sums.tsv.zst'))}
files = sum(map(len, written.values())); same = sum(a == b for kind in written for a, b in zip(written[kind], expected.get(kind, [])))
print('part %s: %d files written, %d of them with the published sum' % (part, files, same))
if same != files or files != sum(map(len, expected.values())):
    print('OTHER LAST DIGITS THAN THE PUBLISHED SUMS. Needed: an AMD processor with AVX-512 and numpy 2.5.3 with its own OpenBLAS, see README.md')
    sys.exit(3)
