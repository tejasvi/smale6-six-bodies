"""rows_of_modules.py MODULE|@FILE DATA WORK: the lines of data/leaves.tsv.zst for the modules asked (a leaf and its Facts file share one line), in one file for each arithmetic: WORK/rows.<number>.tsv. Prints the numbers."""
import os, re, subprocess, sys
a, data, work = sys.argv[1:4]; names = open(a[1:]).read().split() if a.startswith('@') else [a]; want = {re.sub(r'Facts$', '', n) for n in names}; files = {}; left = set(want)
p = subprocess.Popen(['zstd', '-dcq', os.path.join(data, 'leaves.tsv.zst')], stdout=subprocess.PIPE, text=True); p.stdout.readline()
for l in p.stdout:
    r = l.rstrip('\n').split('\t'); m = 'NT%s.%s%s%s' % (r[0], r[1], '' if r[4] == '2' else 'P' + ('' if r[2] == 'whole' else r[2]), r[3])
    if m in left:
        left.discard(m); k = r[6] if r[6] in '1234' else '1'; files.setdefault(k, []).append(l)
        if not left: break
p.stdout.close(); p.kill(); p.wait()
for k, v in files.items(): open(os.path.join(work, 'rows.%s.tsv' % k), 'w').writelines(v)
if left: sys.exit('no line for: ' + ' '.join(sorted(left)[:5]) + (' and %d more' % (len(left) - 5) if len(left) > 5 else '') + ' (texts.list names the files that are given as texts)')
print(' '.join(sorted(files)))
