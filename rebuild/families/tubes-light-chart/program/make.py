"""make.py MODULE OUT | --all OUT [PROCESSES] | --list : see make.sh and README.md.
data/blocks.tsv.zst has one line a block:  name, number of the writer named in the head, one letter for the digits of every certificate (l long form, s short form),
the certificates in their order as  module:number,number,..  ; a module name that begins with the name of the cell has ~ in its place.  Lines that begin with # name the writers."""
import sys, os, subprocess, multiprocessing
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, HERE + '/program'); import digits, texts
def blocks(name=None):
    """the lines of the table as (block, writer, letters, certificates); only the one with this name, if a name is given"""
    p = subprocess.Popen(['zstd', '-dcq', HERE + '/data/blocks.tsv.zst'], stdout=subprocess.PIPE, encoding='utf-8'); W = {}
    for l in p.stdout:
        w = l.rstrip('\n').split('\t')
        if w[0][0] == '#': W[w[0][1:]] = w[1]; continue
        if name is not None and w[0] != name: continue
        c = w[0].rsplit('_', 1)[0]; yield w[0], W[w[1]], w[2], [(m.replace('~', c, 1), 'c' + k) for m, _, r in (x.partition(':') for x in w[3].split(' ')) for k in r.split(',')]
        if name is not None: p.terminate(); return
def write(out, module, text):
    f = '%s/%s.lean' % (out, module.replace('.', '/')); os.makedirs(os.path.dirname(f), exist_ok=True)
    with open(f + '.part', 'w', encoding='utf-8') as o: o.write(text)
    os.replace(f + '.part', f)
def make(out, block, writer, letters, certs, which='DT'):
    Q = {}; missing = []
    for m in sorted({m for m, _ in certs}):
        f = next((f for f in ('%s/GCPL/%s.lean' % (out, m), '%s/data/certificates/GCPL/%s.lean' % (HERE, m)) if os.path.exists(f)), None)
        if f is None: missing.append('GCPL.' + m)
        else:
            with open(f, encoding='utf-8') as t: Q[m] = digits.certificates(t.read())
    if missing: raise SystemExit('missing certificates, put their Lean texts at %s/GCPL/<name>.lean: %s' % (out, ' '.join(missing)))
    unread = ['GCPL.%s.%s' % (m, c) for m, c in certs if c not in Q[m]]
    if unread: raise SystemExit('the text at %s/GCPL is there, but these certificates do not stand in it in a form that this program reads: %s' % (out, ' '.join(unread)))
    get = lambda m, c: Q[m][c]; form = dict(zip(certs, letters)); assert len(letters) == len(certs)
    if 'T' in which: write(out, 'E1FLJ.T' + block, texts.tube_file(block, writer, certs, get))
    if 'D' in which: write(out, 'E1FLD.D' + block, texts.digit_file(block, writer, certs, get, lambda m, c: digits.digits(Q[m][c], form[m, c] == 's')))
def one(x):
    try: make(*x); return x[1], None
    except SystemExit as e: return x[1], str(e)
if __name__ == '__main__':
    if sys.argv[1] == '--list':
        for b in blocks(): print('E1FLD.D%s\nE1FLJ.T%s' % (b[0], b[0]))
    elif sys.argv[1] == '--all':
        n = 0
        with multiprocessing.Pool(int(sys.argv[3]) if len(sys.argv) > 3 else 1) as P:
            for b, e in P.imap_unordered(one, ((sys.argv[2],) + b for b in blocks()), 4):
                if e: P.terminate(); raise SystemExit('block %s: %s' % (b, e))
                n += 2
        print(n, 'files written')
    else:
        m = sys.argv[1]
        if m[:7] not in ('E1FLD.D', 'E1FLJ.T'): raise SystemExit('this program writes E1FLD.D.. and E1FLJ.T.. only, not ' + m)
        b = next(blocks(m[7:]), None)
        if b is None: raise SystemExit('no such block: ' + m)
        make(sys.argv[2], *b, which=m[6])
