"""write_certificates.py MODULE OUT          the text of one module to OUT/<its path>.lean
write_certificates.py --tree TREE OUT     all modules of one tree
write_certificates.py --sums TREES STEP FIRST LANES   (test) no files: one line MODULE TAB SHA-256 TAB seconds for every STEP-th module of the trees named in the file TREES
NUMBERS names the folder with the three compiled programs 'numbers', 'plain' and 'fused' (make.sh compiles them)."""
import hashlib, json, os, re, subprocess, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import table, text
# letters of the zeros: program, rule for a second try, and the step rule 1 or 0 (README.md)
PROGRAM = {'p': ('numbers', 'w', {}), 's': ('numbers', 'w', {'PREDICT': '1'}), 'y': ('plain', 'w', {'END_POWERS': '-3,-3,3,3,4,0,0,0,0,0'}), 'w': ('fused', 'w', {}), 'v': ('fused', 'a', {})}; RUNNING = {}
# letters of the pairs: a rule of pair.py and what decides about the last digits: kernel and block sizes of the linear algebra behind numpy, and the vector unit numpy may use
ONE = {'OMP_NUM_THREADS': '1', 'OPENBLAS_NUM_THREADS': '1', 'MKL_NUM_THREADS': '1'}; AVX2 = {'NPY_DISABLE_CPU_FEATURES': 'X86_V4 AVX512_ICL AVX512_SPR'}
SETTING = {'a': {'OPENBLAS_CORETYPE': 'SkylakeX', 'OPENBLAS_L2_SIZE': '1024'}, 'b': {'OPENBLAS_CORETYPE': 'SkylakeX', 'OPENBLAS_L2_SIZE': '512'}, 'd': {'OPENBLAS_CORETYPE': 'Haswell', 'OPENBLAS_L2_SIZE': '512', **AVX2}}


def program(letters):
    if letters not in RUNNING:
        name, rule, more = PROGRAM[letters[0]]
        RUNNING[letters] = subprocess.Popen([os.path.join(os.environ['NUMBERS'], name)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1, env=dict(os.environ, SAFE=letters[1], RULE=rule, **more))
    return RUNNING[letters]
def ask(line, letters='p1'): p = program(letters); p.stdin.write(line + '\n'); p.stdin.flush(); return p.stdout.readline()


def zero_file(tree, line, chart, zero, k, item):
    mask, rows = item; C = []; ready = set()
    for node, box, start, letters in rows:
        way = 'centre' if letters[2:] == 'c' else 'single'; letters = letters[:2]      # c: the 20 numbers are the exact centre, no Newton steps
        if letters not in ready: ready.add(letters); program(letters).stdin.write('chart %s %s\n' % (' '.join(map(str, chart[0])), ' '.join(map(str, chart[1]))))
        a = ask('%s %s %d %s' % (way, ' '.join(map(str, box)), mask, ' '.join('%.17g' % v for v in start)), letters)
        if a.startswith('none') or not a: sys.exit('no certificate for box %d of %s' % (node, zero))
        C.append(json.loads(a))
    return 'LBHPT.%s.%sC%d' % (tree, text.plain(zero), k), text.zero_text(tree, zero, k, [r[0] for r in rows], C, line[4])


def pair_file(tree, line, chart, node, item):
    import pair      # numpy only here, after the setting
    names, jf, box, start, letters = item; c = pair.pair(ask, chart[0], chart[1], box, jf, start, letters[1])
    if c is None: sys.exit('no certificate for the pair on box %d' % node)
    return 'LBHPT.%s.P%d' % (tree, node), text.pair_text(tree, node, names, c, line[6])


def under(setting):      # numpy reads its setting when it starts: this program once more, with the setting in the environment
    flags = open('/proc/cpuinfo').read() if os.path.exists('/proc/cpuinfo') else 'avx512f fma '; able = setting == 'd' or 'avx512f' in flags; want = dict(ONE, **SETTING[setting if able else 'd'])      # without AVX-512 the AVX2 kernels take over
    if any(os.environ.get(k) != v for k, v in want.items()) or ('NPY_DISABLE_CPU_FEATURES' in os.environ) != ('NPY_DISABLE_CPU_FEATURES' in want):
        e = dict(os.environ, **want); ('NPY_DISABLE_CPU_FEATURES' in want) or e.pop('NPY_DISABLE_CPU_FEATURES', None); os.execve(sys.executable, [sys.executable, '-B'] + sys.argv, e)
    if len(sys.argv) > 1 and sys.argv[1] == '--sums': return
    import atexit, numpy; why = []
    if numpy.__version__ != '2.5.3': why.append('numpy is %s, not 2.5.3' % numpy.__version__)
    if not able: why.append('this file was made with AVX-512 kernels and the processor has none')
    if ' fma ' not in flags.replace('\n', ' ') + ' ': why.append('the processor has no fused multiply-add')
    if why: print('other last digits than the published file are possible: ' + '; '.join(why), file=sys.stderr); atexit.register(lambda: (sys.stdout.flush(), sys.stderr.flush(), os._exit(3)))


def put(out, module, x):
    f = os.path.join(out, *module.split('.')) + '.lean'; os.makedirs(os.path.dirname(f), exist_ok=True); t = '%s.part%d' % (f, os.getpid()); open(t, 'w').write(x); os.replace(t, f)      # whole or not at all


def main():
    if len(sys.argv) < 3: sys.exit(__doc__)
    if sys.argv[1] == '--sums': import run_all; return run_all.main(sys.argv[2:])
    if sys.argv[1] in ('--tree', '--pairs'):      # --pairs: the pairs of one setting, called by --tree
        tree, out = sys.argv[2:4]; line = table.trees()[tree]; chart, zeros, pairs = table.read(line)
        if sys.argv[1] == '--tree':
            for (z, k), item in zeros.items(): put(out, *zero_file(tree, line, chart, z, k, item))
            for s in sorted({x[4][0] for x in pairs.values()}): subprocess.run([sys.executable, '-B', os.path.abspath(__file__), '--pairs', tree, out, s], check=True)
        else:
            under(sys.argv[4])
            for n, item in pairs.items():
                if item[4][0] == sys.argv[4]: put(out, *pair_file(tree, line, chart, n, item))
        return
    module, out = sys.argv[1:3]; w = module.split('.'); T = table.trees()
    if len(w) != 3 or w[0] != 'LBHPT' or w[1] not in T: sys.exit('no such module: ' + module)
    tree, line = w[1], T[w[1]]; chart, zeros, pairs = table.read(line)
    if re.fullmatch(r'P\d+', w[2]) and int(w[2][1:]) in pairs: item = pairs[int(w[2][1:])]; under(item[4][0]); return put(out, *pair_file(tree, line, chart, int(w[2][1:]), item))
    for (z, k), item in zeros.items():
        if w[2] == '%sC%d' % (text.plain(z), k): return put(out, *zero_file(tree, line, chart, z, k, item))
    sys.exit('no such module: ' + module)


if __name__ == '__main__': main()
