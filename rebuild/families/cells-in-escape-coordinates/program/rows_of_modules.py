"""rows_of_modules.py MODULE|@FILE|ALL DATA ROWS: the lines of data/leaves.tsv.zst for the modules asked for go to the file ROWS, lines of one kind together; prints how many of each kind"""
import subprocess, sys
M, D, W = sys.argv[1:4]; want = None if M == 'ALL' else {l.split()[0] for l in open(M[1:]) if l.strip()} if M[0] == '@' else {M}; R = {}; seen = set()
p = subprocess.Popen(['zstd', '-dcq', '--long=27', D + '/leaves.tsv.zst'], stdout=subprocess.PIPE, text=True)
for l in p.stdout:
    m, k = l.split('\t', 2)[:2]
    if want is None or m in want: R.setdefault(k, []).append(l); seen.add(m)
if p.wait(): sys.exit('data/leaves.tsv.zst cannot be read (zstd)')
if want is not None and want - seen: sys.exit('this program writes no file %s (%d of %d names)' % (sorted(want - seen)[0], len(want - seen), len(want)))
with open(W, 'w') as o:
    for k in sorted(R): o.writelines(R[k])
print(' '.join('kind %s: %d' % (k, len(R[k])) for k in sorted(R)))
