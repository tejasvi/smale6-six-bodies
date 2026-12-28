"""make.py LIBRARY OUT MODULE [PROCESSES]: writes the Lean text of a module to OUT/<path>.lean.   MODULE may be  all:<beginning>  for every module whose name begins so.
make.py --list: the names of all modules.   make.py LIBRARY --sums NUMBER ..: for every text of these tables one line, module and SHA-256; nothing is written to a file.
End: 0 all written, 1 a name is not known, 3 the compiler changed the order of the operations (nothing is written then)."""
import concurrent.futures, ctypes, hashlib, lzma, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE]
import charts, table
DATA = os.path.join(HERE, '..', 'data')
TRIAL = 'a841f47df3c8fda3a626a74758b1c02b7fe47c32ae312e781fbd8da861442e4d'      # SHA-256 of two certificates, one in each order of the matrix library


class Numbers:
    """numbers.c and the charts that were asked for"""
    def __init__(self, library):
        self.lib = ctypes.CDLL(os.path.abspath(library))
        self.lib.certificates.restype = ctypes.c_long
        self.formulas, self.known = charts.formulas(DATA + '/charts.txt.xz'), {}

    def chart(self, name):
        if name not in self.known:
            self.known[name] = charts.handle(self.lib, self.formulas[name])
        return self.known[name]

    def text(self, block):
        return table.text(self.lib, self.chart, block)

    def trial(self):
        n, h = self.chart('mx1/Q48Adev_em_sm')
        start = [8388609, -2538161, 12582912, 12313744, 12313744, 12313744, 8388608, 0, 10575660, -7264737, 3299412, 3299412, 3299412, -14529495]
        box, rad = [7906757932709102747648, 9592306918328966840320, 290142196707511001929482, 7706371938546926747648, 9297159013149614014464, 96714065569170333976495], [1] * 14
        w = [table.certificates(self.lib, h, ctypes.create_string_buffer(self.lib.state_size()), 83, n, box, rad, [1, o, 0, 0], [x / 2 ** 24 for x in start], [])[0] for o in (0, 1)]
        return hashlib.sha256(' '.join(w).encode()).hexdigest()


def index():      # number of a table, its files, the first and the last module in the order of the names
    return [l.rstrip('\n').split('\t') for l in open(DATA + '/index.tsv') if l[0] != '#']


def blocks(k):
    return table.blocks('%s/tables/%s.tab.xz' % (DATA, k))


def one_table(library, out, k, names, beginning):
    N, done = Numbers(library), []
    for m, b in blocks(k).items():
        if m in names or beginning is not None and m.startswith(beginning):
            p = '%s/%s.lean' % (out, m.replace('.', '/'))
            os.makedirs(os.path.dirname(p), exist_ok=True)
            q = '%s.part%d' % (p, os.getpid())
            with open(q, 'w', encoding='utf-8', newline='\n') as f:
                f.write(N.text(b))
            os.replace(q, p)
            done.append(m)
    return done


def main(library, out, name, processes):
    if Numbers(library).trial() != TRIAL:
        print('the compiler changed the order of the operations: the last digits would be others', file=sys.stderr)
        return 3
    beginning = name[4:] if name.startswith('all:') else None
    if beginning is None:
        T = [r[0] for r in index() if r[2] <= name <= r[3]]
    else:
        T = [r[0] for r in index() if r[3] >= beginning and (r[2] <= beginning or r[2].startswith(beginning))]
    if processes > 1 and len(T) > 1:
        with concurrent.futures.ProcessPoolExecutor(processes) as P:
            done = [m for f in [P.submit(one_table, library, out, k, {name}, beginning) for k in T] for m in f.result()]
    else:
        done = [m for k in T for m in one_table(library, out, k, {name}, beginning)]
    if not done:
        print('not a module of this folder: ' + name, file=sys.stderr)
    return 0 if done else 1


if __name__ == '__main__':
    a = sys.argv[1:]
    if a == ['--list']:
        for f in ('leaves-l', 'leaves-lc'):
            print(lzma.open(HERE + '/../names/%s.txt.xz' % f, 'rt').read(), end='')
    elif a[1:2] == ['--sums']:
        N = Numbers(a[0])
        for k in a[2:]:
            for m, b in blocks(k).items():
                print(m + '\t' + hashlib.sha256(N.text(b).encode()).hexdigest())
    elif len(a) in (3, 4):
        sys.exit(main(a[0], a[1], a[2], int(a[3]) if len(a) == 4 else 1))
    else:
        raise SystemExit(__doc__)
