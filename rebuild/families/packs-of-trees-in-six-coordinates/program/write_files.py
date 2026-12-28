"""write_files.py MODULE OUT [LANES]: writes the Lean text of MODULE to OUT/MODULE.lean. MODULE = @LIST: the modules of the file LIST, one a line; all: every file of this folder.
Every text is compared with its published sum; the end code is 3 when one differs.
data/files.xz: the files in blocks, one xz stream a block, one line a file: module; number of its form; its sum; its certificates, each as name:box:T0:TR (packs.py), with | between them.
data/blocks.tsv: first module, place and bytes of each block. data/forms.json: the running texts. data/new_sums.tsv.xz: module, SHA-256 in the list of the Lean sources,
SHA-256 of the text as this folder writes it."""
import bisect, hashlib, json, lzma, os, sys
from multiprocessing import get_context
H = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, H + '/program'); import packs as P
D = H + '/data/'; FORMS = json.load(open(D + 'forms.json')); BLOCKS = [l.rstrip('\n').split('\t') for l in open(D + 'blocks.tsv') if l[0] != '#']


def put(job):
    n, names = job; bad = 0; done = []
    with open(D + 'files.xz', 'rb') as f: f.seek(int(BLOCKS[n][1])); t = lzma.decompress(f.read(int(BLOCKS[n][2]))).decode()
    for l in t.split('\n'):
        if not l: continue
        m, k, h, r = l.split('\t')
        if names is not None and m not in names: continue
        b = P.text(FORMS[int(k)], m, r.split('|')).encode(); done.append(m)
        if hashlib.sha256(b).hexdigest() != h: bad += 1; print(m + ': this text differs from the published one', file=sys.stderr)
        q = '%s/%s.lean' % (OUT, m); z = '%s.part%d' % (q, os.getpid()); open(z, 'wb').write(b); os.replace(z, q)
    return bad, done


def main(module, out, lanes='1'):
    global OUT
    OUT = out; w = {}
    if module == 'all': jobs = [(n, None) for n in range(len(BLOCKS))]; names = None
    else:
        names = {l.strip() for l in open(module[1:]) if l.strip()} if module[0] == '@' else {module}; first = [b[0] for b in BLOCKS]
        for m in names: w.setdefault(max(0, bisect.bisect_right(first, m) - 1), set()).add(m)
        jobs = sorted(w.items())
    bad, done = 0, []
    for b, d in (get_context('fork').Pool(int(lanes)).imap_unordered(put, jobs) if int(lanes) > 1 else map(put, jobs)): bad += b; done += d
    if names is not None and len(done) != len(names): print('no module of this folder: ' + min(names - set(done)), file=sys.stderr); sys.exit(1)
    sys.exit(3 if bad else 0)


if __name__ == '__main__': main(*sys.argv[1:])
