"""make_texts.py NAME OUT          one file
make_texts.py @LIST OUT LANES    the names in the file LIST, one a line
make_texts.py all OUT LANES      all files
Every text is held against its SHA-256 in data/sums.tsv; one with another sum is named, and the program ends with code 3."""
import hashlib, os, re, sys, time
H = os.path.dirname(os.path.abspath(__file__)); D = H + '/../data/'; sys.dont_write_bytecode = True; sys.path.insert(0, H)
SQ, SUM, FRAME = {}, {}, None
def load():
    global FRAME
    if FRAME is not None: return
    for l in open(D + 'squares.tsv', encoding='utf-8'): r = l.rstrip('\n').split('\t'); SQ[r[0]] = r[1:]
    for l in open(D + 'sums.tsv', encoding='utf-8'): n, h = l.split(); SUM[n] = h
    FRAME = [p.split('\n') for p in open(D + 'closing_file.txt', encoding='utf-8').read().split('\n==\n')]
def text(name):
    import texts
    q, f = name.rsplit('_', 1); way, split, form, tree, B = SQ[q]; B = [b.split(':') for b in B.split(' ')]; s = texts.Square(q, tree, [tuple(map(int, b[:7])) for b in B], form == 'old')
    if f == 'Anc': return s.base()
    if f == 'PE': return s.regions_text()
    if f == 'Final': return s.closing(FRAME)
    m = re.match(r'P(\d+)(S|A|B)(\d*)$', f)
    if m: return s.structure(int(m[1])) if m[2] == 'S' else s.part(int(m[1]), m[2], int(m[3]))
    import box, roots
    i = int(f[1:]); x, dx = s.at[i]; w = texts.whole(dx); t, h = s.tau(i); at = lambda p: (2 * int(p.split('.')[1]) + 1) * ((w - 1) << int(p.split('.')[0]))
    roots.prepare(way, texts.whole(x) / texts.ONE, int(B[i][7]), [at(p) / texts.ONE for p in B[i][8].split(',') if p]); c, why = box.certify((texts.whole(x), 0, 0, 0), (t, 0, 0, 0), w, h, split == 'split')
    if c is None: sys.exit('%s: a disc was refused (%s)' % (name, why))
    return box.box_text(q, i, c)
def one(a):
    name, out = a; load()
    try: t = text(name).encode()
    except BaseException as e: return name, None, '%s: %s' % (type(e).__name__, e)
    h = hashlib.sha256(t).hexdigest(); p = '%s/.%s.%d' % (out, name, os.getpid())
    with open(p, 'wb') as f: f.write(t)
    os.replace(p, '%s/%s.lean' % (out, name)); return name, h, len(t)
def main():
    if len(sys.argv) < 3: sys.exit(__doc__)
    load(); w, out = sys.argv[1:3]; lanes = int(sys.argv[3]) if len(sys.argv) > 3 else 1; L = list(SUM) if w == 'all' else open(w[1:]).read().split() if w[0] == '@' else [w]; bad = [n for n in L if n not in SUM]
    if bad: sys.exit('no file of this folder: ' + ' '.join(bad[:5]))
    os.makedirs(out, exist_ok=True); L.sort(key=lambda n: not re.search(r'_D\d+$', n)); good = 0; raw = open(os.environ['RAW'], 'w') if os.environ.get('RAW') else None
    if lanes > 1 and len(L) > 1:
        import multiprocessing; pool = multiprocessing.get_context('spawn').Pool(min(lanes, len(L))); R = pool.imap_unordered(one, [(n, out) for n in L], 1 if len(L) < 40 * lanes else 4)
    else: R = (one((n, out)) for n in L)
    for n, h, size in R:
        if raw and h: raw.write('%s\t%s\n' % (n, h)); raw.flush()
        if h == SUM[n]:
            good += 1
            if re.search(r'_D\d+$', n) or len(L) < 200: print('%s right, %d bytes' % (n, size), flush=True)
        else: print('%s %s' % (n, 'FAILED: %s' % size if h is None else 'HAS ANOTHER SUM (other last digits, or a fault)'), flush=True)
    print('%d files, %d right' % (len(L), good)); sys.exit(0 if good == len(L) else 3)
if __name__ == '__main__': main()
