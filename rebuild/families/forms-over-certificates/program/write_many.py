"""write_many.py NAMES OUT TEXTS LANES [LISTS]: the texts of many modules (one name a line), several processes side by side; the lists are read once.
A text that is there already is left alone. Prints the number written and the names that failed."""
import sys, os, glob, subprocess, multiprocessing as M
import write_forms as F
def one(a):
    m, G, out, texts = a; p = os.path.join(out, m.replace('.', '/') + '.lean')
    if os.path.exists(p): return m, 'there'
    try: s = F.text(m, G, texts)
    except Exception as e: return m, 'FAILED ' + repr(e)[:200]
    os.makedirs(os.path.dirname(p), exist_ok=True); open(p + '.part', 'w').write(s); os.rename(p + '.part', p); return m, 'written'
if __name__ == '__main__':
    names, out, texts, n = sys.argv[1:5]; lists = sys.argv[5] if len(sys.argv) > 5 else os.path.join(F.D, '..', 'data'); want = {l.strip() for l in open(names) if l.strip()}; J = []
    for f in sorted(glob.glob(os.path.join(lists, '*.tsv*'))):
        p = subprocess.Popen(['zstd', '-dcqf', '--long=27', f] if f.endswith('.zst') else ['cat', f], stdout=subprocess.PIPE, text=True)
        for l in p.stdout:
            m, c = l.rstrip('\n').split('\t')
            if m in want: J.append((m, c)); want.discard(m)
        p.wait()
    k = {}; J.sort(key=lambda x: x[1])
    with M.Pool(int(n), maxtasksperchild=200) as P:
        for m, r in P.imap_unordered(one, [(m, [(g.rsplit(':', 1)[0], F.span(g.rsplit(':', 1)[1])) for g in c.split(';')], out, texts) for m, c in J], chunksize=1):
            k[r.split(' ')[0]] = k.get(r.split(' ')[0], 0) + 1
            if r[0] == 'F': print(m, r, flush=True)
    print(' '.join('%s %d' % x for x in sorted(k.items())), 'not in the lists', len(want), ' '.join(sorted(want)[:5])); sys.exit(1 if want or 'FAILED' in k else 0)
