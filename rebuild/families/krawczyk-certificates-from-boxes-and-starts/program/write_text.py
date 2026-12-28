#!/usr/bin/env python3
"""write_text.py MODULE OUT, or write_text.py --many NAMES OUT LANES (NAMES = a file with module names, or the word all): writes Lean texts to OUT/<path of the module>.lean.

data/blocks.tsv: number, first and last module, number of modules of every block; the modules are sorted by name.
data/frames/<number>.txt.xz: the texts of a block without their packed numbers, one behind the other, a line @@@@ between them; @W@ stands for the list of the widths, @P@ for the list of the packed numbers.
data/certificates/<number>.txt.xz: for every text a line  F module chart rule n , then n lines, one a certificate:
  C  box  corrections           computed by program/certificate (see the head of certificate.cpp)
  D  W  P  box  corrections     computed too, because the next one starts from it, but W and P stand here
  S  W  P                       not computed, W and P stand here
data/sums.tsv.xz: the SHA-256 of every text.  A text is written only if it has this sum."""
import bisect, hashlib, lzma, os, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = HERE + '/../data'
BLOCKS = [l.rstrip('\n').split('\t') for l in open(DATA + '/blocks.tsv')]


def read(kind, block):
    with lzma.open('%s/%s/%s.txt.xz' % (DATA, kind, block), 'rt') as f: return f.read()


def sums():
    with lzma.open(DATA + '/sums.tsv.xz', 'rt') as f: return dict(l.rstrip('\n').split('\t') for l in f)


def block_of(m):
    i = bisect.bisect_right([b[1] for b in BLOCKS], m) - 1
    return BLOCKS[i][0] if i >= 0 and m <= BLOCKS[i][2] else None


def texts(block, want):
    """(module, text) for the wanted modules of a block"""
    lines = read('certificates', block).split('\n'); jobs, files, p = [], [], 0
    while p < len(lines) - 1:
        _, m, chart, rule, n = lines[p].split(); n = int(n); body = lines[p + 1:p + 1 + n]; p += 1 + n; C = []; job = []
        for l in body:
            k, r = l.split(' ', 1)
            if k == 'C': C.append(None); job.append('0 ' + r)
            else:
                w, x = r.split(' ', 2)[:2]; C.append((k, w, x))
                if k == 'D': job.append('0 ' + r.split(' ', 2)[2])
        files.append((m, C)); jobs += ['F %s %s %s %d' % (m, chart, rule, len(job))] + job if m in want else []
    a = subprocess.run([HERE + '/certificate', DATA + '/graphs'], input='\n'.join(jobs) + '\n', stdout=subprocess.PIPE, text=True, check=True).stdout.split('\n'); p = 0; frames = read('frames', block).split('@@@@\n')
    for (m, C), frame in zip(files, frames):
        if m not in want: continue
        if a[p].split()[1] != m: raise RuntimeError('the answers are out of order at ' + m)
        p += 1; W, P = [], []
        for c in C:
            if c is None or c[0] == 'D': w, x = a[p].split(); p += 1
            if c is not None: w, x = c[1:]
            W.append(w); P.append('0x' + x)
        yield m, frame.replace('@W@', ', '.join(W), 1).replace('@P@', ', '.join(P), 1)


def write(block, want, out, S):
    bad = 0
    for m, t in texts(block, want):
        if hashlib.sha256(t.encode()).hexdigest() != S[m]:
            print('%s: other last digits than the published text; nothing written (the arithmetic needs an x86-64 processor and g++)' % m, file=sys.stderr); bad += 1; continue
        fn = os.path.join(out, m.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(fn), exist_ok=True)
        with open(fn, 'w') as o: o.write(t)
    return bad


def _one(a): return write(*a)


def main():
    if sys.argv[1] == '--many':
        import multiprocessing
        names, out, lanes = sys.argv[2], sys.argv[3], int(sys.argv[4]); S = sums(); want = set(S) if names == 'all' else set(open(names).read().split()); lost = want - set(S)
        if lost: sys.exit('no such module: ' + ' '.join(sorted(lost)[:5]))
        B = {}
        for m in want: B.setdefault(block_of(m), set()).add(m)
        with multiprocessing.get_context('fork').Pool(max(1, min(lanes, len(B)))) as P: bad = sum(P.imap_unordered(_one, [(b, w, out, {m: S[m] for m in w}) for b, w in sorted(B.items())]))
        print(len(want) - bad, 'texts written,', bad, 'not'); sys.exit(3 if bad else 0)
    m, out = sys.argv[1:3]; b = block_of(m); S = sums()
    if b is None or m not in S: sys.exit('no such module: ' + m)
    sys.exit(3 if write(b, {m}, out, S) else 0)


if __name__ == '__main__': main()
