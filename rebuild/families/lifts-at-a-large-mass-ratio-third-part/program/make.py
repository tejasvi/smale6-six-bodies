#!/usr/bin/env python3
"""make.py MODULE OUT                writes the Lean text of one module of this folder to OUT/<path>.lean
make.py --part BATCH OUT          writes all files of one batch, for instance  --part T01A20  (SymTMProd.T01A20.*)
make.py --all OUT [JOBS]          writes all files, with JOBS processes side by side
make.py --list                    all modules of the folder, one name a line

Plain Python is enough, and every machine gives the same digits."""
import json, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.dont_write_bytecode = True
import lifts, tables
NAME = re.compile(r'SymTMProd\.(\w+)\.(E\d+)')


def write(out, module, text):
    p = os.path.join(out, *module.split('.')) + '.lean'; os.makedirs(os.path.dirname(p), exist_ok=True); q = '%s.%d' % (p, os.getpid())
    with open(q, 'w', encoding='utf-8', newline='') as f: f.write(text)
    os.replace(q, p)


def made(batch, q, wanted=None):
    """(module, text) for the files of a batch, or only for one of them"""
    for n, e in q.items():
        if wanted in (None, n): yield 'SymTMProd.%s.%s' % (batch, n), '\n'.join(lifts.dead('SymTM.Prod.%s.%s' % (batch, n), tables.unpack(e))) + '\n'


def job(a):
    out, b, s = a
    for m, t in made(b, json.loads(s)): write(out, m, t)


def main():
    a = sys.argv[1:]; B = tables.batches(); every = lambda: ((b, s) for i in sorted(set(B.values())) for b, s in tables.lines(i))
    if a == ['--list']:
        for b, s in every(): print('\n'.join('SymTMProd.%s.%s' % (b, n) for n in json.loads(s)))
        for m, _ in tables.texts(): print(m)
        return
    if a[:1] == ['--all'] and len(a) in (2, 3):
        import multiprocessing
        with multiprocessing.get_context('fork').Pool(int(a[2]) if len(a) > 2 else 1) as P:
            for _ in P.imap_unordered(job, ((a[1], b, s) for b, s in every()), chunksize=4): pass
        for m, t in tables.texts(): write(a[1], m, t)
        return
    part = a[:1] == ['--part']
    if len(a) != 2 + part or a[part].startswith('-'): sys.exit(__doc__)
    m = NAME.fullmatch(a[0]); b, n = (a[1], None) if part else m.groups() if m else (None, None); done = 0
    for x, s in tables.lines(B[b]) if b in B else ():
        if x == b:
            for k, t in made(b, json.loads(s), n): write(a[-1], k, t); done += 1
    if not done or part:
        for k, t in tables.texts():
            if k == a[0] or part and k.startswith('SymTMProd.%s.' % b): write(a[-1], k, t); done += 1
    if not done: sys.exit('%s is not a %s of this folder' % (a[part], 'batch' if part else 'module'))


if __name__ == '__main__': main()
