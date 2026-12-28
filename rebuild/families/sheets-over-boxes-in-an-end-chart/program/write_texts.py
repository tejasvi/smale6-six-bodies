"""write_texts.py: writes the Lean texts of the sheets over boxes in an end chart (modules C147DBE1.L<sheet>.T<leaf>, U<leaf>, P<number>).

    write_texts.py MODULE OUT          the text of MODULE below OUT (points in the name are folders)
    write_texts.py --many NAMES OUT    the texts of all modules of the file NAMES (one a line), LANES processes side by side (else one a processor)
    write_texts.py --names             all names"""
import os
import re
import sys
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sheets as S  # noqa: E402

HALF = 2 ** 79                                # |A| > 1/2 is proved with every certificate
_memo = {}


def maker():
    with open(os.path.join(S.DATA, 'heads.txt'), encoding='utf-8') as f:
        return f.read().strip()


def sheet(name):
    if name not in _memo:
        _memo[name] = S.Sheet(S.table()[name])
    return _memo[name]


def write(out, mod, text):
    f = os.path.join(out, *mod.split('.'))
    os.makedirs(os.path.dirname(f), exist_ok=True)
    part = '%s.part%d' % (f, os.getpid())
    with open(part, 'w', encoding='utf-8', newline='\n') as g:
        g.write(text)
    os.replace(part, f + '.lean')


def certificate(s, i):
    import tube as T
    if 'limits' not in _memo:
        _memo['limits'] = T.limits()
    steps, way = s.way[i]
    Y = T.start(_memo['limits'][s.root], way[0], steps)
    for b in way:
        Y = T.solve(Y, T.centre(b)[0])
    return T.certificate(Y, way[-1])


def job(a):
    """the files of one leaf, or of one number P"""
    name, kinds, i, out = a
    import texts as X
    s, m = sheet(name), maker()
    if 'P' in kinds:
        if ('pairs', name) not in _memo:
            _memo['pairs', name] = s.pairs()
        write(out, '%s.L%s.P%02d' % (X.NS, name, i), X.file_P(name, i, _memo['pairs', name][i * X.PER_FILE:(i + 1) * X.PER_FILE], s.boxes, m))
        return 1
    D = certificate(s, i)
    if 'T' in kinds:
        write(out, '%s.L%s.T%04d' % (X.NS, name, i), X.file_T(name, i, s.boxes[i], D, HALF, m))
    if 'U' in kinds:
        write(out, '%s.L%s.U%04d' % (X.NS, name, i), X.file_U(name, i, D, S.KAP[int(s.kap[i], 16)], HALF, m))
    return len(kinds)


def main(a):
    if a[0] == '--names':
        for n, l in S.table().items():
            s = S.Sheet(l)
            k = len(s.boxes)
            for x in ['T%04d' % i for i in range(k)] + ['U%04d' % i for i in range(k)] + ['P%02d' % i for i in range((len(s.pairs()) + 21) // 22)]:
                print('C147DBE1.L%s.%s' % (n, x))
        return
    out, names = a[-1], [a[0]]
    if a[0] == '--many':
        with open(a[1], encoding='utf-8') as f:
            names = [l.split()[0] for l in f if l.strip()]
    todo, tab = {}, S.table()
    for m in names:
        k = re.fullmatch(r'C147DBE1\.L(\w+)\.([TUP])(\d+)', m)
        if not k or k.group(1) not in tab:
            sys.exit('no such module: ' + m)
        key = k.group(1), 'P' if k.group(2) == 'P' else 'TU', int(k.group(3))
        todo[key] = todo.get(key, '') + k.group(2)
    jobs = [(n, kinds, i, out) for (n, _, i), kinds in sorted(todo.items())]
    if any('P' not in j[1] for j in jobs):
        versions()
    lanes = min(len(jobs), int(os.environ.get('LANES', '0')) or os.cpu_count() or 1)
    if lanes > 1:
        with Pool(lanes) as p:
            for _ in p.imap_unordered(job, jobs, chunksize=min(32, len(jobs) // (4 * lanes) + 1)):
                pass
    else:
        for j in jobs:
            job(j)


def versions():
    """the last digits hang on numpy and on the kernels for AVX2: without them another text would come out, so nothing is written"""
    import tube
    np = tube.np
    missing = [] if np.__version__.startswith('2.5.') else ['numpy 2.5 (this is %s)' % np.__version__]
    if not missing and not np._core._multiarray_umath.__cpu_features__.get('AVX2'):
        missing.append('a processor with AVX2')
    if missing:
        print('nothing is written: the published last digits need ' + ' and '.join(missing), file=sys.stderr)
        sys.exit(3)


if __name__ == '__main__':
    if len(sys.argv) != (4 if sys.argv[1:2] == ['--many'] else 2 if sys.argv[1:2] == ['--names'] else 3):
        sys.exit(__doc__)
    main(sys.argv[1:])
