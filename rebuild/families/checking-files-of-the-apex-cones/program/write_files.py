"""write_files.py MODULE OUT [LANES]: writes the Lean text of MODULE to OUT/MODULE.lean. MODULE = the name of a cone (GbP3DCApexB_K15x26x16x36sfull): all its files; all: every file of this folder; sums: no texts, only OUT/sums.tsv
(module TAB SHA-256). Every text is compared with its published sum in data/sums.tsv.xz; the end code is 3 when one differs.
data/cones.tsv: cone; place and bytes in pieces.xz; place and bytes in sums.tsv.xz; number of files, of chunks, of leaves, of witnesses.
data/pieces.xz: one xz stream a cone. First one line for each file: its number; number of the data file that it imports; number of its frame (frames.json: the lines before and behind, how many digits the numbers have, the two versions);
then its theorems in order as words: c<w>:<a>-<b> the chunks a to b, h<w>:<a>-<b> the heads of the leaves a to b, w<w>:<leaf>:<a>-<b> the witnesses a to b of a leaf; <w> is the number of the wording in wordings.json. Then an empty line and,
for the chunks in the order of their numbers, one line each: the ends of the four intervals of its box, the ones that are equal to those of the chunk before left out.
Marks in frames and wordings: 1 the data file, 2 the cone, 3 the last part of its name, 4 _<leaf>_<witness>, 5 the number of the chunk or leaf, 6 the box."""
import hashlib, json, lzma, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); T = [l.rstrip('\n').split('\t') for l in open(H + '/data/cones.tsv') if l[0] != '#']; FRAMES = json.load(open(H + '/data/frames.json')); WORDS = json.load(open(H + '/data/wordings.json'))


def part(name, at, size):
    with open(H + '/data/' + name, 'rb') as f: f.seek(int(at)); return lzma.decompress(f.read(int(size))).decode()


def box_text(b):
    n = ['(%d)' % x if x < 0 else '%d' % x for x in b]; return '(TM1Box.mk %s)' % ' '.join(['(TIvl.mk %s %s)' % (n[i], n[i + 1]) for i in range(0, 8, 2)])


def files(row, want=None):
    """the files of a cone, or only the one with this name: (module, text)"""
    cone = row[0]; last = cone.split('_', 1)[1]; top, _, low = part('pieces.xz', row[1], row[2]).partition('\n\n'); boxes = []; b = [0] * 8
    for l in low.splitlines(): b = [int(x) if x else y for x, y in zip(l.split(','), b)]; boxes.append(b)
    seen = {}; n = 0                                                                              # chunk -> its place in the list of boxes: the chunks of all files, in order
    for l in top.splitlines():
        for w in l.split(' ')[3:]:
            if w[0] == 'c': a, z = map(int, w.split(':')[1].split('-')); seen.update({k: n + k - a for k in range(a, z + 1)}); n += z - a + 1
    for l in top.splitlines():
        i, d, f, *words = l.split(' '); pre, post, si, sd, vi, vd = FRAMES[int(f)]; m = '%s_S%0*d_v%s' % (cone, si, int(i), vi)
        if want not in (None, m): continue
        show = lambda x: x.replace('\x01', '%s_D%0*d_v%s' % (cone, sd, int(d), vd)).replace('\x02', cone).replace('\x03', last); out = [show(pre)]
        for w in words:
            k, *r = w.split(':'); t = WORDS[int(k[1:])]; a, z = map(int, r[-1].split('-'))
            for x in range(a, z + 1):
                if k[0] == 'c': out.append(t.replace('\x06', box_text(boxes[seen[x]])).replace('\x05', str(x)))
                elif k[0] == 'h': out.append(t.replace('\x05', str(x)))
                else: out.append(t.replace('\x04', '_%s_%d' % (r[0], x)).replace('\x05', r[0]))
        yield m, ''.join(out)[:-1] + show(post)


def put(out, row, want, texts):
    sums = dict([l.split('\t') for l in part('sums.tsv.xz', row[3], row[4]).split('\n') if l]); bad = 0
    if want and want not in sums: sys.exit('no module of this folder: ' + want)
    for m, t in files(row, want):
        b = t.encode(); h = hashlib.sha256(b).hexdigest()
        if h != sums.get(m): bad += 1; print(m + ': this text differs from the published one', file=sys.stderr)
        if texts: p = '%s/%s.lean' % (out, m); r = '%s.part%d' % (p, os.getpid()); open(r, 'wb').write(b); os.replace(r, p)
        else: print(m + '\t' + h)
    return bad


def main(module, out, lanes='1', first=None):
    if module in ('all', 'sums'):
        if first is not None: sys.exit(3 if sum([put(out, r, None, module == 'all') for r in sorted(T, key=lambda r: -int(r[5]))[int(first)::int(lanes)]]) else 0)
        P = [subprocess.Popen([sys.executable, '-I', '-B', os.path.abspath(__file__), module, out, lanes, str(k)], stdout=subprocess.PIPE) for k in range(int(lanes))]
        with ThreadPoolExecutor(len(P)) as e: S = list(e.map(lambda p: p.communicate()[0].decode(), P))
        if module == 'sums': open(out + '/sums.tsv', 'w').write(''.join(sorted([l for s in S for l in s.splitlines(True)])))
        c = [p.returncode for p in P]; sys.exit('a process ended with a fault' if any([x not in (0, 3) for x in c]) else 3 if any(c) else 0)
    rows = {r[0]: r for r in T}; q = module if module in rows else re.sub(r'_S\d+_v\d+$', '', module)
    if q not in rows: sys.exit('no module of this folder: ' + module)
    sys.exit(3 if put(out, rows[q], None if module in rows else module, True) else 0)


if __name__ == '__main__': main(*sys.argv[1:])
