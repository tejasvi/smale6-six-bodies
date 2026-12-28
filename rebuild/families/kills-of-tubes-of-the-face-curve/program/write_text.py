"""python3 write_text.py MODULE OUT          the Lean text of one module to OUT/<its path>.lean
python3 write_text.py --all OUT LANES     the texts of all modules, LANES at a time

The entries lie in data/entries/*.zst, sorted by name; data/entries.tsv names the first module of each file. An entry holds the
module name, one letter for the setting of the linear algebra library (empty: no certificate has to be computed), 18 numbers for
every finer certificate in the text, and the text. The numbers are those of the tube from which the finer certificate starts,
over 2^64: middle and half width of its box (3 + 3) and the constant terms of its six centre polynomials (real part, imaginary
part). In the text a single @ behind ':=' in the definitions f<n>_rR, f<n>_rI, f<n>_X, f<n>_Y stands for the numbers of the finer
certificate f<n>; its degrees are read off the line  theorem f<n>_ok : checkE K.. K.. K.. K.. , and these lines give the order.
Needs the command zstd, and numpy for the files with a finer certificate."""
import bisect
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# the last digits depend on the kernels of the linear algebra library: which of them were at work is kept in the entry
SETTINGS = dict(a=dict(OPENBLAS_CORETYPE='SkylakeX'), c=dict(OPENBLAS_CORETYPE='Haswell', OPENBLAS_L2_SIZE='512'))
KEYS = ('OPENBLAS_CORETYPE', 'OPENBLAS_L2_SIZE', 'NPY_DISABLE_CPU_FEATURES')
MARK = re.compile(r'^noncomputable def (f\d+_(?:rR|rI|X|Y)) : [^=]*:= @$')
DEGREES = re.compile(r'^theorem (f\d+)_ok : checkE K(\d+) K(\d+) K(\d+) K(\d+) ', re.M)


def index():
    with open(HERE + '/data/entries.tsv') as f:
        return [line.rstrip('\n').split('\t') for line in f if line[0] != '#']


def entries(name):
    z = subprocess.run(['zstd', '-dcq', '--long=27', HERE + '/data/entries/' + name], stdout=subprocess.PIPE, check=True).stdout
    for line in z.decode().split('\n'):
        if line:
            yield json.loads(line)


def environment(letter):
    """the variables that have to be set before numpy is loaded"""
    want = dict(SETTINGS[letter])
    if letter == 'a' and 'avx512f' not in open('/proc/cpuinfo').read():
        print('this processor has no AVX-512: the last digits of the certificates will differ', file=sys.stderr)
        want = dict(SETTINGS['c'])
    env = {k: v for k, v in os.environ.items() if k not in KEYS}
    env.update(want, OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1')
    return env


def filled(module, numbers, text, charts):
    """the text with the numbers of its finer certificates"""
    from certificate import certificate, list_term, pair_term
    terms = {}
    for i, (name, *K) in enumerate(DEGREES.findall(text)):
        gR, gM, cd, yd = map(int, K)
        w = numbers[18 * i:18 * i + 18]
        z = certificate(charts[module.split('.')[1]], w[0:3], w[3:6], list(zip(w[6::2], w[7::2])), (cd, yd, gR, gM))
        if z is None:
            sys.exit('no certificate %s for %s' % (name, module))
        terms[name + '_rR'] = terms[name + '_rI'] = list_term(str, z['r'])
        terms[name + '_X'] = list_term(lambda p: pair_term(cd, p), z['X'])
        terms[name + '_Y'] = list_term(lambda row: list_term(lambda p: pair_term(yd, p), row), z['Y'])
    out = []
    for line in text.split('\n'):
        m = MARK.match(line)
        out.append(line[:-1] + terms[m[1]] if m else line)
    return '\n'.join(out)


def write(entry, out, charts):
    module, letter, numbers, text = entry
    path = os.path.join(out, *module.split('.')) + '.lean'
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w', encoding='utf-8') as f:
        f.write(filled(module, numbers, text, charts) if letter else text)


def charts():
    from certificate import Chart
    with open(HERE + '/data/charts.json') as f:
        return {tag: Chart(p) for tag, p in json.load(f).items()}


def again(letter, *args):
    """this program once more with the right environment"""
    return [sys.executable, '-B', os.path.abspath(__file__), '--ready', letter, *args], environment(letter)


def find(module):
    ix = index()
    k = bisect.bisect_right([first for first, _ in ix], module) - 1
    entry = next((e for e in entries(ix[k][1]) if e[0] == module), None) if k >= 0 else None
    if entry is None:
        sys.exit('no entry for ' + module)
    return entry


def main():
    sys.set_int_max_str_digits(0)
    if sys.argv[1] == '--ready':                                      # the environment is set: letter, then module OUT, or file OUT NUMBER OF
        letter, what, out = sys.argv[2:5]
        if what.endswith('.zst'):
            k, n, ch = int(sys.argv[5]), int(sys.argv[6]), None
            for i, e in enumerate(e for e in entries(what) if e[1] == letter):
                if i % n == k:
                    ch = ch or charts()
                    write(e, out, ch)
        else:
            write(find(what), out, charts())
    elif sys.argv[1] == '--all':
        out, lanes, running = sys.argv[2], int(sys.argv[3]), []
        for _, name in index():
            letters = set()
            for e in entries(name):
                if e[1]:
                    letters.add(e[1])
                else:
                    write(e, out, None)
            for letter in sorted(letters):
                for k in range(8):
                    command, env = again(letter, name, out, str(k), '8')
                    running.append(subprocess.Popen(command, env=env))
                    while len(running) >= lanes:
                        running[0].wait()
                        running = [p for p in running if p.poll() is None]
        for p in running:
            p.wait()
    else:
        module, out = sys.argv[1:3]
        entry = find(module)
        if entry[1]:
            command, env = again(entry[1], module, out)
            sys.exit(subprocess.run(command, env=env).returncode)
        write(entry, out, None)


if __name__ == '__main__':
    main()
