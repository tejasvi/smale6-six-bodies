"""make.py: writes the Lean texts of the families WDL1.F, WDL1.Q97b and WT1L.FQ from the tables in data/.

    make.py OUT MODULE ..            these modules
    make.py OUT -l LIST              the modules of a list, one a line
    make.py OUT -p PART ..           all modules of the parts of the table (0 .. 255; the part of a module is the number of its cell modulo 256);
                                     7:0/20 .. 7:19/20 = part 7 in twenty pieces, for many processors
    make.py -s ..                    with -s in place of OUT: writes nothing, prints  module TAB SHA-256 of the text
The programs zero, radius_helper and facecert are taken from the folder BUILD (make.sh compiles them)."""
import hashlib
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import boxes  # noqa: E402
import f_text  # noqa: E402
import rows  # noqa: E402
import texts  # noqa: E402

DATA = os.path.join(HERE, '..', 'data')
BUILD = os.environ.get('BUILD', os.path.join(HERE, '..', 'build'))
FORM = {'H': '1', 'S': '0'}                 # order of the steps in numpy's library: Haswell, SkylakeX (linear.py)
CELL = re.compile(r'\.c(\d+)(?:_|$)')
KEY = re.compile(r'\.c(\d+)_k(\d+)_(\d+)_')


def lines(path, missing=False):
    if missing and not os.path.exists(path) and not os.path.exists(path + '.zst'):
        return
    if os.path.exists(path + '.zst'):
        p = subprocess.Popen(['zstd', '-dcq', path + '.zst'], stdout=subprocess.PIPE, text=True, encoding='utf-8')
        yield from p.stdout
        p.wait()
    else:
        with open(path, encoding='utf-8') as f:
            yield from f


def tables():
    ng = {}
    for l in lines(DATA + '/charts.tsv'):
        a, n, g = l.split('\t')
        ng[a] = int(n), int(g)
    cells, heads = {}, {}
    for l in lines(DATA + '/cells.tsv'):
        a, lo, hi = l.rstrip('\n').split('\t')[:3]
        cells[a] = tuple(int(x) for x in lo.split(',')), tuple(int(x) for x in hi.split(','))
        heads[a] = l.rstrip('\n').split('\t')[3]
    return ng, cells, heads


class Certs:
    """certificates of one file, from its entry in the table"""
    def __init__(self, ng):
        self.ng, self.p = ng, {}

    def program(self, key):
        if key not in self.p:
            env = dict(os.environ)
            if key == 'C':
                cmd = [BUILD + '/facecert', DATA + '/graphs']
            else:
                env.update(LINEAR=BUILD + '/linear.so', LINEAR_FORM=FORM[key], OPENBLAS_NUM_THREADS='1', RADIUS_HELPER=BUILD + '/radius_helper', ZERO_HELPER='%s/zero %s/graphs' % (BUILD, DATA))
                cmd = [sys.executable, '-B', HERE + '/certs.py', DATA]
            self.p[key] = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, env=env)
        return self.p[key]

    def __call__(self, tag, spans, q):
        c, n = q['cert'], len(q['leaves'])
        if c is None:
            sys.stderr.write(q['lk'] + ': its certificates are not in the table\n')
            return None
        p, base = c['engine'] != 'M' and self.program(c['engine']), re.sub(r'_S(_conj)?$', '', tag)
        if c['engine'] == 'C':
            t = ['F f %s %d %d' % (base, c['rule'], n)]
            for j, i in enumerate(q['leaves']):
                s = '.'
                if j in c['starts']:
                    b, v = c['starts'][j]
                    s = 's ' + ' '.join(str(v[k // 2 + 6 * (k % 2)] << (80 - b)) for k in range(12))
                cor, vs = c['cor'][j]
                box = c['boxes'].get(j) or spans[i][0] + spans[i][1]
                t.append('%d %s %s %s %d%s' % (q['M'][j], ' '.join(map(str, box)), s, ' '.join(map(str, cor)), len(vs), ''.join(' %d %d' % v for v in vs)))
            p.stdin.write('\n'.join(t) + '\n')
            p.stdin.flush()
            p.stdout.readline()
        else:
            N, g = self.ng[tag]
            bx = [(c['boxes'][j][:3], c['boxes'][j][3:]) if j in c['boxes'] else boxes.driver_box(N, g, *spans[i]) for j, i in enumerate(q['leaves'])]
            job = dict(chart=base, conj=tag.endswith('_conj'), M=q['M'], boxes=bx, starts=c['starts'], given=sorted(c['given']))
            if c['engine'] == 'M':                           # both kernels go through the file; every leaf is taken from the one that its letter names
                res = {}
                for key in 'HS':
                    z = c['kernels']
                    if key in z.upper():
                        w = self.program(key)
                        w.stdin.write(json.dumps(dict(job, slow=[j for j in range(n) if z[j] == key.lower()], given=[j for j in range(n) if z[j].upper() != key])) + '\n')
                        w.stdin.flush()
                        res[key] = [w.stdout.readline().split() for _ in range(n)]
                return [c['given'][j] if j in c['given'] else (lambda x: (int(x[0]), int(x[1], 16)))(res[c['kernels'][j].upper()][j]) for j in range(n)]
            p.stdin.write(json.dumps(job) + '\n')
            p.stdin.flush()
        out = []
        for j in range(n):                                   # single certificates can stand in the table as they are
            x = p.stdout.readline().split()
            out.append(c['given'][j] if j in c['given'] else (int(x[0]), int(x[1], 16)))
        return out


def main():
    a = sys.argv[1:]
    out = None if a[0] == '-s' else a[0]
    a = a[1:]
    ng, cells, heads = tables()
    certs = Certs(ng)
    want, parts, piece = None, [], {}
    if a[0] == '-p':
        for x in a[1:]:
            p, _, q = x.partition(':')
            parts.append(int(p))
            piece[int(p)] = tuple(int(v) for v in q.split('/')) if q else (0, 1)
        whole = {p for p in parts if piece[p][0] == 0}           # boxes of cells and single texts go with the first piece
    else:
        want = [x.strip() for x in open(a[1])] if a[0] == '-l' else a
        want = {x for x in want if x}
        parts = sorted({int(CELL.search(x).group(1)) % 256 for x in want if CELL.search(x)})
    left = set(want or ())

    def give(m, t):
        left.discard(m)
        if out is None:
            print('%s\t%s' % (m, hashlib.sha256(t.encode()).hexdigest()), flush=True)
        else:
            p = os.path.join(out, *m.split('.')) + '.lean'
            os.makedirs(os.path.dirname(p), exist_ok=True)
            with open(p, 'w', encoding='utf-8') as f:
                f.write(t)
    for m in cells:                                          # boxes of the cells; the usual words of the comment stand in the table as an empty field, '-' = the text is not from here
        if heads[m] != '-' and (m in left or want is None and int(CELL.search(m).group(1)) % 256 in whole):
            give(m, f_text.text_CB(m, *map(list, cells[m]), heads[m]))
    for part in parts:
        fixed = set()
        for l in lines(DATA + '/texts/%d.jsonl' % part, missing=True):      # files that follow no rule: the text itself
            m, t = json.loads(l)
            fixed.add(m)
            if want is None and part in whole or m in left:
                give(m, t)
        keys = None if want is None else {'_'.join(m.groups()) for m in map(KEY.search, left) if m}
        for i, l in enumerate(lines(DATA + '/roots/%d.tsv' % part)):
            if (keys is not None and l[:l.index('\t')] not in keys) if want is not None else i % piece[part][1] != piece[part][0]:
                continue
            o = rows.line_in(l, cells.__getitem__)
            sp = []

            def of(q, bx):
                sp.append(1) if sp else sp.append(boxes.spans(o['r']['tree'], *o['cell']))
                return certs(o['r']['tag'], sp[0], q)
            for m, t in texts.texts(o, ng, of, None if want is None else left):
                if m not in fixed:
                    give(m, t)
    if left:
        sys.exit('not in the tables: ' + ' '.join(sorted(left)[:5]))


if __name__ == '__main__':
    main()
