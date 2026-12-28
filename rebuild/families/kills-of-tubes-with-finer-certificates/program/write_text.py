"""python3 write_text.py MODULE OUT          the Lean text of one module to OUT/<its path>.lean
python3 write_text.py --all OUT LANES     the texts of all modules, LANES at a time

Every text is held against the SHA-256 of the published one (data/sums.tsv.zst). Exit code 0: the same bytes;
3: written, but with other last digits than the published text, a line on stderr says why; 1: something else failed.
The entries lie in data/entries/*.zst, sorted by name, 500 in a file; data/entries.tsv names the first module of each file.
Needs numpy and the command zstd."""
import bisect
import hashlib
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# the last digits depend on the kernels of the linear algebra library: which of them were at work is kept in the entry
WIDE = dict(OPENBLAS_CORETYPE='SkylakeX')
NARROW = dict(OPENBLAS_CORETYPE='Haswell', OPENBLAS_L2_SIZE='512')
SETTINGS = dict(a=WIDE, b=dict(WIDE, OPENBLAS_L2_SIZE='2048'), c=NARROW,
                d=dict(NARROW, NPY_DISABLE_CPU_FEATURES='X86_V4 AVX512_ICL AVX512_SPR'))
KEYS = ('OPENBLAS_CORETYPE', 'OPENBLAS_L2_SIZE', 'NPY_DISABLE_CPU_FEATURES')


def index():
    with open(HERE + '/data/entries.tsv') as f:
        return [line.rstrip('\n').split('\t') for line in f]


def entries(name):
    z = subprocess.run(['zstd', '-dcq', HERE + '/data/entries/' + name], stdout=subprocess.PIPE, check=True).stdout
    for line in z.decode().splitlines():
        yield json.loads(line)


def environment(letter):
    """the variables that have to be set before numpy is loaded"""
    want = dict(SETTINGS[letter])
    if want['OPENBLAS_CORETYPE'] == 'SkylakeX' and 'avx512f' not in open('/proc/cpuinfo').read():
        want = dict(NARROW)
    env = {k: v for k, v in os.environ.items() if k not in KEYS}
    env.update(want, OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1')
    return env


def published():
    """the SHA-256 of every published text"""
    z = subprocess.run(['zstd', '-dcq', HERE + '/data/sums.tsv.zst'], stdout=subprocess.PIPE, check=True).stdout
    return dict(line.split('\t') for line in z.decode().splitlines())


def write(entry, out, charts, sums):
    """writes one text; true if it is the published one, byte for byte"""
    from kills import text_of
    module, letter, numbers, marked = entry
    path = os.path.join(out, *module.split('.')) + '.lean'
    text = text_of(module, numbers, marked, charts).encode()
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'wb') as f:
        f.write(text)
    if hashlib.sha256(text).hexdigest() == sums[module]:
        return True
    lacks = SETTINGS[letter]['OPENBLAS_CORETYPE'] != os.environ['OPENBLAS_CORETYPE']
    print('%s: other last digits than the published text (%s)' % (
        module, 'this processor has no AVX-512' if lacks else 'README.md names the versions that were tested'), file=sys.stderr)
    return False


def charts():
    from certificate import Chart
    with open(HERE + '/data/charts.json') as f:
        return {tag: Chart(p) for tag, p in json.load(f).items()}


def again(letter, *args):
    """this program once more with the right environment"""
    return [sys.executable, '-B', os.path.abspath(__file__), '--ready', letter, *args], environment(letter)


def one(module):
    ix = index()
    k = bisect.bisect_right([first for first, _ in ix], module) - 1
    entry = next((e for e in entries(ix[k][1]) if e[0] == module), None) if k >= 0 else None
    if entry is None:
        sys.exit('no entry for ' + module)
    return entry


def main():
    sys.set_int_max_str_digits(0)
    if sys.argv[1] == '--ready':                                      # the environment is set: letter, then module OUT or file OUT
        letter, what, out = sys.argv[2:5]
        ch, sums = charts(), published()
        same = [write(e, out, ch, sums) for e in (entries(what) if what.endswith('.zst') else [one(what)]) if e[1] == letter]
        sys.exit(0 if all(same) else 3)
    elif sys.argv[1] == '--all':
        out, lanes, running, codes = sys.argv[2], int(sys.argv[3]), [], set()
        for _, name in index():
            for letter in sorted({e[1] for e in entries(name)}):
                command, env = again(letter, name, out)
                running.append(subprocess.Popen(command, env=env))
                while len(running) >= lanes:
                    running[0].wait()
                    codes |= {p.returncode for p in running if p.poll() is not None}
                    running = [p for p in running if p.returncode is None]
        codes |= {p.wait() for p in running}
        sys.exit(1 if codes - {0, 3} else max(codes))
    else:
        module, out = sys.argv[1:3]
        command, env = again(one(module)[1], module, out)
        sys.exit(subprocess.run(command, env=env).returncode)


if __name__ == '__main__':
    main()
