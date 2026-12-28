"""make.py MODULE OUT: writes the Lean text of one module of the package LCW below OUT.   make.py @LIST OUT LANES: of every module of a list (a cell in each process).   make.py all OUT LANES: all of them.   make.py names: the names of all modules.
The numbers of the certificates are read out of the texts of the package GCPL: OUT/GCPL/<name>.lean has to stand there first for every module that a wanted text needs (make.py needs MODULE names them). The texts of the kinds B4, V4, T4, P4, K4 need none."""
import sys, os, re, collections
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, HERE + '/program'); sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0); sys.setrecursionlimit(20000)
import tables, texts
CELLS = sorted(f[:-3] for f in os.listdir(HERE + '/data/cells') if f.endswith('.xz'))


def cell_of(module):
    m = re.fullmatch(r'LCW\.[A-Z]\d\.(Qm?\d+_\d+_\d+[a-z]+?)(?:h[12])?(?:_\d+)?', module)
    if not m or m.group(1) not in CELLS: sys.exit('not a module of this folder: ' + module)
    return m.group(1)


class Numbers:
    """num(module): prefix -> (pc, h, B), the numbers of the certificates of one module of GCPL, out of its text"""
    line = re.compile(r'^noncomputable def (c\d+)_(pc|h|B) : [^=]* := (.*)$', re.M)
    def __init__(s, out): s.out = out; s.had = {}
    def __call__(s, module):
        if module not in s.had:
            p = os.path.join(s.out, module.replace('.', '/') + '.lean')
            if not os.path.exists(p): sys.exit('the text of the module %s has to stand at %s first' % (module, p))
            R = collections.defaultdict(dict)
            for a, k, v in s.line.findall(open(p, encoding='utf-8').read()):
                n = [int(x) for x in re.findall(r'-?\d+', v)]; R[a][k] = [n[i:i + 4] for i in range(0, len(n), 4)] if k == 'B' else n
            s.had[module] = {a: (r['pc'], r['h'], r['B']) for a, r in R.items()}
        return s.had[module]


def write(out, module, text):
    p = os.path.join(out, module.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p + '.part', 'w', encoding='utf-8') as f: f.write(text)
    os.replace(p + '.part', p)


def cell(job):
    q, want, out = job; F = texts.files(tables.read(HERE + '/data/cells/%s.xz' % q), Numbers(out))
    for m in want if want is not None else F:
        if m not in F: sys.exit('not a module of this folder: ' + m)
        write(out, m, F[m]())
    return q


def told(job):
    """cell(job) in a list: the sentence with which it gives up, or nothing (a process of a pool that ends by itself never answers, and the list would wait for it)"""
    try: cell(job)
    except SystemExit as e: return str(e)


def names(q): return list(texts.files(tables.read(HERE + '/data/cells/%s.xz' % q), None))


def needs(module):
    """the modules of GCPL whose numbers the text of module needs: the text is written once with noughts in place of all numbers"""
    asked = {}; nought = ([0] * 3, [0] * 3, [[0] * 4] * 12)
    def num(m): asked[m] = 1; return collections.defaultdict(lambda: nought)
    texts.files(tables.read(HERE + '/data/cells/%s.xz' % cell_of(module)), num)[module](); return list(asked)


if __name__ == '__main__':
    what, out = sys.argv[1], sys.argv[2] if len(sys.argv) > 2 else ''
    if what == 'names':
        for q in CELLS: print('\n'.join(names(q)))
        sys.exit()
    if what == 'needs': print('\n'.join(needs(out))); sys.exit()
    if what == 'all': J = [(q, None, out) for q in CELLS]
    else:
        L = [l.strip() for l in open(what[1:]) if l.strip()] if what.startswith('@') else [what]; G = collections.OrderedDict()
        for m in L: G.setdefault(cell_of(m), []).append(m)
        J = [(q, w, out) for q, w in G.items()]
    os.makedirs(out, exist_ok=True)
    if len(J) == 1: cell(J[0])
    else:
        import multiprocessing as mp
        with mp.get_context('fork').Pool(int(sys.argv[3]) if len(sys.argv) > 3 else 1, maxtasksperchild=1) as pool:
            said = sorted(x for x in pool.imap_unordered(told, J, 1) if x)
        if said: sys.exit('\n'.join(said))
