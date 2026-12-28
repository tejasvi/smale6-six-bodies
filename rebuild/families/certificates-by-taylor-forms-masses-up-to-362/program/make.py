"""make.py MODULE OUT          writes the Lean text of MODULE to OUT/<its path>.lean
make.py ALL OUT [LANES]     writes the texts of all modules, LANES of them side by side (default: all processors, 64 at most)
make.py CHECK [LANES]       makes all texts, writes nothing, compares every sum
make.py CHECK LANES FILE    the same for the modules whose names stand in FILE ("-": all); a fourth word names a file for the full SHA-256 of every text

data/parts.tsv        part (the name of a module without its number) and the two settings of the numeric library under which its files were written
data/boxes.tsv.zst    every certificate: file, name, class, the two cut degrees DM and DK, the ends of the three intervals in units of 2^-40
data/joints.tar.zst   the 87 joints as they are
data/sums.tsv.zst     the first 16 digits of the SHA-256 of every text
Code 0: every text has its published sum. Code 3: texts were made, but some with other digits; one sentence says so."""
import hashlib, json, os, subprocess, sys, tarfile
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data')


def wide():
    """does this processor have AVX-512"""
    if os.environ.get('NO_AVX512'): return False
    try: return ' avx512f' in open('/proc/cpuinfo').read(20000)
    except OSError: return True


def packed(table):
    p = subprocess.Popen(['zstd', '-dcq', '--long=27', os.path.join(DATA, table)], stdout=subprocess.PIPE, text=True)
    for line in p.stdout: yield line.rstrip('\n').split('\t')
    if p.wait(): sys.exit('data/%s could not be read to its end' % table)


def main():
    a = sys.argv[1:]
    if not a or (a[0] != 'CHECK' and len(a) < 2): sys.exit(__doc__)
    cores = str(min(64, os.cpu_count() or 1)); sums = {m: s for m, s in packed('sums.tsv.zst')}
    if a[0] == 'CHECK': out, lanes, want = '-', a[1] if len(a) > 1 else cores, {l.strip() for l in open(a[2]) if l.strip()} if len(a) > 2 and a[2] != '-' else set(sums)
    elif a[0] == 'ALL': out, lanes, want = a[1], a[2] if len(a) > 2 else cores, set(sums)
    else: out, lanes, want = a[1], str(min(8, os.cpu_count() or 1)), {a[0]}
    no = sorted(want - set(sums))
    if no: sys.exit('no such module: ' + no[0])
    done = {}; part = lambda m: m.split('.')[2].rsplit('_', 1)[0]
    if any(m.startswith('CN2T.C.') for m in want):
        p = subprocess.Popen(['zstd', '-dcq', '--long=27', os.path.join(DATA, 'joints.tar.zst')], stdout=subprocess.PIPE)
        with tarfile.open(fileobj=p.stdout, mode='r|') as t:
            for f in t:
                m = f.name[:-5].replace('/', '.')
                if not f.isfile() or m not in want: continue
                b = t.extractfile(f).read(); done[m] = hashlib.sha256(b).hexdigest()
                if out != '-':
                    q = os.path.join(out, f.name); os.makedirs(os.path.dirname(q), exist_ok=True)
                    with open('%s.%d' % (q, os.getpid()), 'wb') as g: g.write(b)
                    os.replace('%s.%d' % (q, os.getpid()), q)
        p.stdout.close(); p.wait()
    task = {}
    if len(done) < len(want):
        for f, name, cls, dm, dk, ends in packed('boxes.tsv.zst'):
            m = 'CN2T.L.' + f
            if m in want: task.setdefault(m, []).append([name, cls, int(dm), int(dk), [int(x) for x in ends.split()]])
    for line in open(os.path.join(DATA, 'parts.tsv')):
        q, kernel, cache = line.split(); own = {m: r for m, r in task.items() if part(m) == q}
        if own: setting.setdefault((kernel, cache), {}).update(own)
    other = []; needs = sum(len(own) for (kernel, _), own in setting.items() if kernel == 'SkylakeX'); narrow = needs and not wide()
    if narrow: print('This processor has no AVX-512: %d of these files come out with other last digits, see README.md' % needs, file=sys.stderr, flush=True)
    for (kernel, cache), own in sorted(setting.items()):
        if narrow and kernel == 'SkylakeX': kernel, cache = 'Haswell', '512'          # the other kernel would stop with an illegal instruction
        env = dict(os.environ, OPENBLAS_CORETYPE=kernel, OPENBLAS_L2_SIZE=cache, OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1')
        p = subprocess.Popen([sys.executable, '-B', os.path.join(HERE, 'certificates.py'), out, lanes], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, env=env); p.stdin.write(json.dumps(own)); p.stdin.close()
        for line in p.stdout:
            m, s = line.split(); done[m] = s
            if len(done) % 500 == 0: print(len(done), 'texts', flush=True)
        if p.wait(): sys.exit('the engine stopped')
    if set(done) != want: sys.exit('%d texts were not made' % len(want - set(done)))
    if a[0] == 'CHECK' and len(a) > 3: open(a[3], 'w').write(''.join('%s\t%s\n' % (m, done[m]) for m in sorted(want)))
    other = sorted(m for m in want if done[m][:16] != sums[m]); print('%d texts, %d of them with the published sum' % (len(want), len(want) - len(other)))
    if other:
        print('other last digits than the published sums: ' + ' '.join(other[:20]) + (' ..' if len(other) > 20 else '')); print('Needed: an AMD processor with AVX-512 and numpy 2.5.3 with its own OpenBLAS, see README.md'); sys.exit(3)


setting = {}
main()
