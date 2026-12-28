"""make_text.py MODULE|all OUT: looks up the row of a module in data/leaves.tsv (module, program, settings, arguments) and runs that program with them.
Every program writes one Lean text and one small record beside it; only the text is kept."""
import os
import subprocess
import sys

H = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def rows():
    with open(H + '/data/leaves.tsv') as f:
        for line in f:
            yield line.rstrip('\n').split('\t')


def make(row, out):
    module, program, settings, arguments = row
    folder, name = os.path.join(out, *module.split('.')[:-1]), module.split('.')[-1]
    os.makedirs(folder, exist_ok=True)
    env = {k: v for k, v in os.environ.items() if not k.startswith('FOLD_')}
    env.update(OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1')
    if settings != '-':
        env.update(x.split('=', 1) for x in settings.split(' '))
    r = subprocess.run([sys.executable, '-I', '-B', H + '/program/py/' + program, name] + arguments.split() + [os.path.abspath(folder)],
                       env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    text, record = os.path.join(folder, name + '.lean'), os.path.join(folder, name + '.json')
    if os.path.exists(record):
        os.remove(record)
    if not os.path.exists(text):
        sys.exit('%s: no text was written\n%s' % (module, r.stdout[-2000:]))


def main():
    want, out = sys.argv[1:3]
    found = 0
    for row in rows():
        if want in ('all', row[0]):
            make(row, out)
            found += 1
    if not found:
        sys.exit('%s has no row in data/leaves.tsv' % want)


if __name__ == '__main__':
    main()
