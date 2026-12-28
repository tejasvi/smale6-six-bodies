"""write.py DATA WHAT OUT [PROCESSES]: Lean texts at OUT/<path of the module>.lean.
WHAT = a module: its text, and the other texts of its block beside it;  WHAT = @LIST: the modules named in the file LIST, one a line, and no others;  WHAT = all: every text of the tables.
Each text is written under a name with the number of the process and then renamed, so many calls may write into one OUT side by side."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.dont_write_bytecode = True
import tables
from multiprocessing import Pool
def job(a):
    D, O, row, want = a
    for m, t in tables.texts(D, row, want).items():
        p = '%s/%s.lean' % (O, m.replace('.', '/')); q = '%s.%d.part' % (p, os.getpid()); os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(q, 'w', encoding='utf-8', newline='\n') as f: f.write(t)
        os.replace(q, p)
if __name__ == '__main__':
    D, M, O = sys.argv[1:4]; N = int(sys.argv[4]) if len(sys.argv) > 4 else 1; B = tables.blocks(D)
    if M == 'all': J = [(D, O, B[k], None) for k in sorted(B)]
    else:
        X = tables.index(D); L = [l.strip() for l in open(M[1:]) if l.strip()] if M[0] == '@' else [M]; no = [m for m in L if m not in X]
        if no: sys.exit('no such module in the tables: ' + ' '.join(no[:5]))
        W = {}
        for m in L: W.setdefault(int(X[m]), set()).add(m)
        J = [(D, O, B[k], w if M[0] == '@' else None) for k, w in sorted(W.items())]
    if N > 1 and len(J) > 1:
        with Pool(N) as p: list(p.imap_unordered(job, J))
    else:
        for j in J: job(j)
