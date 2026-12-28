"""write.py MODULE OUT          one text: OUT/<path of the module>.lean
write.py all OUT LANES [SUMS] [KEEP]   every text, LANES processes; SUMS: a list, module TAB SHA-256, that every text is held against (KEEP = 0: nothing is written); the sums as written go to OUT/sums.tsv

A text is a template with marks: P the lines of the certificate of a part with one solution, Q of a part with two solutions close to each other (certificate.py).  The bundles of tubes that a text needs have to stand at OUT/C7T/.. and OUT/C7L/.. (INPUTS.tsv)."""
import hashlib, json, lzma, multiprocessing, os, re, sys, time
sys.dont_write_bytecode = True; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); import certificate as C
DATA = HERE + '/../data/'; TUBE, PACK = {}, {}


class Missing(Exception): pass


def index(): return dict(l.rstrip('\n').split('\t') for l in lzma.open(DATA + 'index.tsv.xz', 'rt'))


def pack(n):
    """one pack: {module: template}"""
    if n not in PACK:
        PACK.clear(); h, t = lzma.open('%stemplates/%s.xz' % (DATA, n), 'rt', newline='').read().split('\n', 1); i = 0; PACK[n] = o = {}
        for m, k in json.loads(h): o[m] = t[i:i + k]; i += k
    return PACK[n]


def tube(name, bundles, out):
    """the numbers of a tube out of the bundle that holds it"""
    if name not in TUBE:
        def text(p, b):
            for f in ('%s/%s/%s.lean' % (out, p, b), '%stubes/%s.txt' % (DATA, b)):
                if os.path.exists(f): return open(f).read()
            raise Missing('the text of the module %s.%s is needed first at %s/%s/%s.lean: see INPUTS.tsv' % (p, b, out, p, b))
        if len(TUBE) > 60: TUBE.clear()
        for p, b in bundles:
            t = text(p, b)
            if name in t: TUBE.update(C.tubes(t, lambda: text('C7L', b), {name}))
            if name in TUBE: break
    return TUBE[name]


def write(m, n, out):
    t = pack(n)[m]; B = re.findall(r'^import (C7[TL])\.((?!Ch|Cse|Kit)\S+)$', t, re.M)

    def fill(x): a = x.group(1).split(' '); v = tuple(map(int, a[4:])); return (C.block if a[0] == 'P' else C.pair_block)(C.part(tube(a[2], B, out), v[4:], v[:4], a[1][0], a[1][1]), int(a[3]))
    return re.sub('\x01([^\x02]*)\x02', fill, t)


def save(m, s, out): f = '%s/%s.lean' % (out, m.replace('.', '/')); os.makedirs(os.path.dirname(f), exist_ok=True); open(f, 'w', newline='').write(s)


def one(a):
    m, n, out, keep = a; s = write(m, n, out)
    if keep: save(m, s, out)
    return m, hashlib.sha256(s.encode()).hexdigest()


def main():
    m, out = sys.argv[1:3]; I = index(); C.start(os.environ['NUMBERS'])
    if m != 'all':
        if m not in I: sys.exit('%s is not one of the %d modules of this folder' % (m, len(I)))
        return save(m, write(m, I[m], out), out)
    L = int(sys.argv[3]); S = dict(l.split()[:2] for l in open(sys.argv[4])) if len(sys.argv) > 4 and sys.argv[4] != '-' else None; keep = not (len(sys.argv) > 5 and sys.argv[5] == '0'); t0 = time.time(); bad = []; n = 0; os.makedirs(out, exist_ok=True)
    with multiprocessing.Pool(L, C.start, (os.environ['NUMBERS'],)) as P, open(out + '/sums.tsv', 'w') as o:
        for x, h in P.imap_unordered(one, [(x, k, out, keep) for x, k in I.items()], chunksize=1):
            o.write('%s\t%s\n' % (x, h)); n += 1
            if S is not None and S.get(x) != h: bad.append(x)
    print('%d texts written, %s, %.0f s' % (n, 'nothing to hold them against' if S is None else 'all equal' if not bad else '%d other than the list: %s' % (len(bad), ' '.join(bad[:5])), time.time() - t0)); sys.exit(1 if bad else 0)


if __name__ == '__main__':
    try: main()
    except Missing as x: sys.exit(str(x))   # code 1
