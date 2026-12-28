"""Writes the Lean texts of the family C143CKPSharp.

make_family.py MODULE OUT              one module, to OUT/<module>.lean
make_family.py all OUT [PROCESSES]     all modules of the folder
make_family.py @LIST OUT [PROCESSES]   the modules named in the file LIST, one a line
make_family.py check [PROCESSES]       makes all texts and compares their SHA-256 with the published ones (data/sums.tsv.xz); no text is kept

Every text is held against its published SHA-256: a text with another sum is named on the screen, and the exit code is 3.

Needed: Python 3 without further packages; from 3.13 on it is faster (math.fma)."""
import hashlib, json, lzma, multiprocessing, os, re, sys, time
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data'); sys.path.insert(0, HERE)
import texts as T
PLAN = OTHER = None


def load():
    global PLAN, OTHER
    if PLAN is None:
        PLAN = T.Plan(os.path.join(DATA, 'plan.json.xz'))
        with lzma.open(os.path.join(DATA, 'other_texts.json.xz'), 'rt', encoding='utf-8') as f: OTHER = json.load(f)


def text(name):
    load()
    if name in OTHER: return OTHER[name]
    for form, make in ((r'CPPk(\d+)_v4', T.chunk_file), (r'HPPk(\d+)_v4', T.head_file), (r'SPPk(\d+)_v4', T.shard_file), (r'SgnX_G(\d+)_v4', T.sign_file), (r'G(\d+)_\w+_v3', T.join_file)):
        m = re.fullmatch(T.ROOT + form, name)
        if m: return make(PLAN, int(m.group(1)))
    raise KeyError(name)


def work(a):
    name, out = a; t = text(name).encode(); h = hashlib.sha256(t).hexdigest()
    if out is None: return name, h
    p = os.path.join(out, name + '.lean')
    with open('%s.%d' % (p, os.getpid()), 'wb') as f: f.write(t)
    os.replace(f.name, p); return name, h                                   # finished files appear in one step


def main(a):
    if len(a) < 1 or a[0] in ('-h', '--help') or (a[0] != 'check' and len(a) < 2): print(__doc__); return 2
    with lzma.open(os.path.join(DATA, 'sums.tsv.xz'), 'rt') as f: S = dict(l.split() for l in f)
    check = a[0] == 'check'; k = 1 if check else 2; names = list(S) if a[0] in ('all', 'check') else open(a[0][1:]).read().split() if a[0][0] == '@' else [a[0]]; lanes = int(a[k]) if len(a) > k else min(len(names), os.cpu_count())
    lost = [n for n in names if n not in S]
    if lost: print('not in this folder: %d, first %s' % (len(lost), lost[0])); return 1
    if not check: os.makedirs(a[1], exist_ok=True)
    J = [(n, None if check else a[1]) for n in names]; n = bad = 0; t0 = time.time(); P = multiprocessing.Pool(lanes) if lanes > 1 else None
    for m, h in (P.imap_unordered(work, J) if P else map(work, J)):
        n += 1
        if S[m] != h: bad += 1; print('OTHER SUM (last digits differ from the published text)', m, flush=True)
        if len(J) > 1 and n % 100 == 0: print('%d of %d texts, %.0f seconds' % (n, len(J), time.time() - t0), flush=True)
    if check: print('texts %d, with the sum of the list %d, with another %d' % (n, n - bad, bad))
    return 1 if n != len(names) else 3 if bad else 0


if __name__ == '__main__': sys.exit(main(sys.argv[1:]))
