"""write_files.py MODULE OUT [LANES]: writes the Lean text of MODULE to OUT/MODULE.lean. MODULE = a chart (a module without M and its number): all its files; all: every file of this folder; sums: no texts, only
OUT/sums.tsv (module TAB SHA-256). Every text is compared with its published sum in data/sums.tsv.xz; the end code is 3 when one differs.
data/charts.tsv: chart; number of files; number of the form in forms.json; what stands in it for {A}, {B}, ..; place and bytes in codes.xz, boxes.xz and sums.tsv.xz.
data/codes.xz: one xz stream a chart, one line a file: the codes of its pieces, one after the other (see slabs.py).
data/boxes.xz: one xz stream a chart, one line a first box: number of its file, lower end and upper end of each interval.
data/sums.tsv.xz: one xz stream a chart, one line a file: module TAB SHA-256.
data/forms.json: the fixed lines of a file behind its first two; {name} = put in by the program."""
import hashlib, json, lzma, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, H + '/program'); import slabs
CHARTS = {r[0]: r for r in [l.rstrip('\n').split('\t') for l in open(H + '/data/charts.tsv') if l[0] != '#']}; FORMS = json.load(open(H + '/data/forms.json'))


def part(name, at, size):
    with open(H + '/data/' + name, 'rb') as f: f.seek(int(at)); return lzma.decompress(f.read(int(size))).decode().splitlines()


class Chart:
    def __init__(self, row):
        self.name = row[0]; form = FORMS[int(row[2])]; self.codes = part('codes.xz', *row[4:6]); self.first = [[] for _ in self.codes]
        for i, w in enumerate(json.loads(row[3])): form = form.replace('{%s}' % chr(65 + i), w)
        for l in part('boxes.xz', *row[6:8]): n, *b = map(int, l.split()); self.first[n].append(tuple(b))
        self.form = re.split(r'\{(\w+)\}', form); self.start = [0]
        for f in self.first: self.start.append(self.start[-1] + len(f))
        self.sums = dict([l.split('\t') for l in part('sums.tsv.xz', *row[8:10])])

    def text(self, n, top=slabs.head): return slabs.file_text(self.name, n, self.start[n], self.first[n], self.codes[n], self.form, top)


def put(out, chart, files, texts):
    bad = 0
    for n in files:
        m = '%sM%d' % (chart.name, n); b = chart.text(n).encode(); h = hashlib.sha256(b).hexdigest()
        if h != chart.sums.get(m): bad += 1; print(m + ': this text differs from the published one', file=sys.stderr)
        if texts: q = '%s/%s.lean' % (out, m); r = '%s.part%d' % (q, os.getpid()); open(r, 'wb').write(b); os.replace(r, q)
        else: print(m + '\t' + h)
    return bad


def main(module, out, lanes='1', first=None):
    if module in ('all', 'sums'):
        if first is not None: sys.exit(3 if sum([put(out, c, range(int(first), len(c.codes), int(lanes)), module == 'all') for c in map(Chart, CHARTS.values())]) else 0)
        P = [subprocess.Popen([sys.executable, '-I', '-B', os.path.abspath(__file__), module, out, lanes, str(k)], stdout=subprocess.PIPE) for k in range(int(lanes))]
        with ThreadPoolExecutor(len(P)) as e: S = list(e.map(lambda p: p.communicate()[0].decode(), P))
        if module == 'sums': open(out + '/sums.tsv', 'w').write(''.join(sorted([l for s in S for l in s.splitlines(True)])))
        c = [p.returncode for p in P]; sys.exit('a process ended with a fault' if any([x not in (0, 3) for x in c]) else 3 if any(c) else 0)
    m = re.fullmatch(r'(.*)M(0|[1-9][0-9]*)', module); name = module if module in CHARTS else m.group(1) if m else ''
    if name not in CHARTS: sys.exit('no module of this folder: ' + module)
    c = Chart(CHARTS[name]); files = range(len(c.codes)) if name == module else [int(m.group(2))]
    if files[-1] >= len(c.codes): sys.exit('no module of this folder: ' + module)
    sys.exit(3 if put(out, c, files, True) else 0)


if __name__ == '__main__': main(*sys.argv[1:])
