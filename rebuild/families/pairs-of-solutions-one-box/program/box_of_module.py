"""box_of_module.py MODULE DATA WORK: finds the box to which a module N3BW.* belongs, writes its row as a table WORK/<key>/row.tsv and prints: key, tag of the row, arithmetic, way of the exclusion."""
import os, re, subprocess, sys
PART = re.compile(r'(?:RB[012]|RS|RA|R|K|T|PT|POSQ|POSC|POSM|POS|IQ|BM|BQ|BC|BN)?$')
SHARED = {'ChartW0P2V1': ('2',), 'ChartW0P2EqV1': ('2',), 'ChartW0P3V1': ('3',), 'ChartW0P3EqV1': ('3',), 'NzW0V1': ('2', '3'), 'NzQWV1': ('2', '3')}
COLS = 'tag cell row_e zero1 zero2 path w J setting worst route bound meets point e0 e1 s0 s1 v0 v1 x0'.split()


def main():
    m, data, work = sys.argv[1:4]
    if not m.startswith('N3BW.'): sys.exit('not a module of the package N3BW: ' + m)
    n = m[5:]; pivot = SHARED.get(n); want = set()
    if pivot is None:
        for pre in ('WNORMQ', 'WNORMC', 'WNORMM', 'WNORM', 'W'):
            if n.startswith(pre):
                r = n[len(pre):]; want |= {r}
                if pre == 'W': want |= {r[:i] for i in range(max(1, len(r) - 4), len(r)) if PART.fullmatch(r[i:])}
    p = subprocess.Popen(['zstd', '-dcq', os.path.join(data, 'boxes.tsv.zst')], stdout=subprocess.PIPE, text=True); hdr = p.stdout.readline().rstrip('\n').split('\t'); row = None
    for l in p.stdout:
        k = l[:l.index('\t')]
        if (pivot is None and k in want) or (pivot is not None and l.split('\t', 2)[1] in pivot and l.endswith('\tK\n')): row = dict(zip(hdr, l.rstrip('\n').split('\t'))); break
    p.stdout.close(); p.kill(); p.wait()
    if row is None: sys.exit('no box for ' + m)
    d = os.path.join(work, row['key']); os.makedirs(d, exist_ok=True)
    out = {c: row.get(c, '-') for c in COLS}; out['tag'] = row['key'][1:]; out['w'] = '0'
    with open(os.path.join(d, 'row.tsv'), 'w') as f: f.write('\t'.join(COLS) + '\n' + '\t'.join(out[c] for c in COLS) + '\n')
    print(row['key'], out['tag'], row['arith'], row['way'])


main()
