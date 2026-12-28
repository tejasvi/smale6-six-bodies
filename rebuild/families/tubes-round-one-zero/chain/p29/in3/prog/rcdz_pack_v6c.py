import collections, gzip, json, multiprocessing as mp, os, sys
def zo(p):
    import io
    b = open(p, 'rb'); m = b.read(2); b.seek(0); return io.TextIOWrapper(gzip.GzipFile(fileobj=b) if m == b'\x1f\x8b' else b, encoding='utf-8')
tk, S, F, O = sys.argv[1:5]; LAST = len(sys.argv) > 5 and sys.argv[5] == '1'; G = int(sys.argv[6]) if len(sys.argv) > 6 else 10; FIRST = int(sys.argv[7]) if len(sys.argv) > 7 else 1001; NP = int(sys.argv[8]) if len(sys.argv) > 8 else 16
for d in ('', '/TAKEN.d', '/OPEN.d', '/TASKS.d'): os.makedirs(O + d, exist_ok=True)
T = [l.rstrip("\n").split("\t") for l in open(tk)]; T = [(t[4] if len(t) > 4 else "%s_%s_%s" % (t[0], t[1], t[2]), int(t[1]), int(t[2]), int(t[3])) for t in T]
MISS = int(os.environ.get("MISS", "20")); taken = {l.strip() for f in os.listdir(O + '/TASKS.d') for l in open(O + '/TASKS.d/' + f)}; there = set(os.listdir(S + '/t')); W = [t for t in T if t[0] in there and t[0] not in taken]
LAST = LAST or sum(t[0] not in there for t in T) <= MISS
nums = [int(f[1:].split('.')[0]) for f in os.listdir(O + '/TASKS.d') if f.startswith('w')]; n0 = max(nums + [FIRST - 1]) + 1
def recs(t):
    if SPLIT:
        r = []
        for w in range(t[2] - 1, t[2] - 1 + t[3]):
            k, i = divmod(w, SPLIT)
            if k not in FC: FC[k] = gzip.open('%s/f%03d.jsonl.gz' % (F, k), 'rt').readlines()
            r.append((json.loads(FC[k][i]), FC[k][i]))
        return r
    if t[1] not in FC: FC[t[1]] = gzip.open('%s/f%03d.jsonl.gz' % (F, t[1]), 'rt').readlines()
    r = [(json.loads(l), l) for l in FC[t[1]][t[2] - 1:t[2] - 1 + t[3]]]; assert len(r) == t[3], ('row not in the record file', t); return r
SPLIT = int(open(os.path.dirname(F.rstrip('/')) + '/SPLIT').read()) if os.path.exists(os.path.dirname(F.rstrip('/')) + '/SPLIT') else 0; FC = {}; XT = set()
for q in sorted(os.listdir('.')) if os.environ.get('NOXT') != '1' else []:
    if q.startswith('todo') and os.path.isdir(q + '/wpk/TAKEN.d') and os.path.realpath(q + '/wpk') != os.path.realpath(O):
        for f in os.listdir(q + '/wpk/TAKEN.d'):
            if not f.endswith('.part'): XT.update(tuple(l.split('\t')[:2]) for l in open(q + '/wpk/TAKEN.d/' + f))
for f in sorted(os.listdir('.')):
    if f.startswith('EXCLUDE_'): XT.update(tuple(l.rstrip('\n').split('\t')[:2]) for l in open(f) if l.strip())
CL = {tuple(l.rstrip('\n').split('\t')[:2]) for l in open('closed_now.tsv')} if os.path.exists('closed_now.tsv') else set()
def ready(t):
    try: st = [json.loads(l) for l in open('%s/t/%s/state.jsonl' % (S, t[0])) if l.endswith('\n')]
    except (OSError, ValueError): return None
    for f in ('mx.jsonl', 'dz.jsonl', 'mixed.jsonl', 'lift.jsonl'):
        p = '%s/t/%s/%s' % (S, t[0], f)
        if os.path.exists(p) and os.path.getsize(p):
            with open(p, 'rb') as h:
                if h.read(2) == b'\x1f\x8b': continue
                h.seek(-1, 2)
                if h.read(1) != b'\n': open('%s/BROKEN.tsv' % O, 'a').write('%s\t%s\n' % (t[0], f)); return None
    want = {(d['id'], x) for d, _ in recs(t) for x in d['lifts']}; return t if want <= {(d['cert_id'], d['lift']) for d in st} else None
def one(a):
    n, ts = a; b = '%s/w%04d' % (O, n); assert not os.path.exists('%s/TASKS.d/w%04d.txt' % (O, n)), n; rec, need, st, ln = [], {}, {}, {}
    for t in ts:
        for d, l in recs(t): rec.append((d['id'], l)); need.update({(d['id'], x): t[0] for x in d['lifts']})
        for l in open('%s/t/%s/state.jsonl' % (S, t[0])): d = json.loads(l); st[(d['cert_id'], d['lift'])] = d['result']
        for f in ('mx.jsonl', 'dz.jsonl', 'mixed.jsonl', 'lift.jsonl'):
            p = '%s/t/%s/%s' % (S, t[0], f)
            if not os.path.exists(p) or not os.path.getsize(p): continue
            for l in zo(p):
                assert l.endswith('\n'), ('broken line', p); d = json.loads(l)
                if f == 'lift.jsonl':
                    for q in d['parts']: q.setdefault('kind', 'v6')
                    l = json.dumps(d) + '\n'
                ln.setdefault((d['cert_id'], d['lift']), (f[:-6], l, '%s.%s' % (d['ns'], d['cert'])))
    out, tak, op, dup, clo = [], [], [], [], []
    for key, t in need.items():
        if key in XT: dup.append('%s\t%s\t%s\n' % (key[0], key[1], t)); continue
        if key in ln and (ln[key][2], key[1]) in CL: clo.append('%s\t%s\t%s\n' % (ln[key][2], key[1], t)); continue
        r = st[key]
        if r in ('mx', 'dz', 'mixed', 'v6') and key in ln: out.append(ln[key][1]); tak.append('%s\t%s\t%s\t%s\t%s\n' % (key[0], key[1], ln[key][0], t, ln[key][2]))
        else: op.append('%s\t%s\t%s\t%s\n' % (key[0], key[1], r if r not in ('mx', 'dz', 'mixed', 'v6') else 'line missing', t))
    w = {k[0] for k in need if k in ln and k not in XT and (ln[k][2], k[1]) not in CL}
    if clo: open('%s/CLOSED.tsv' % O, 'a').write(''.join(clo))
    if dup: open('%s/DOUBLE.tsv' % O, 'a').write(''.join(dup))
    for e, x in (('.rec.jsonl.gz', [l for c, l in rec if c in w]), ('.jsonl.gz', out)):
        with gzip.open(b + e + '.part', 'wt', compresslevel=4) as h: h.write(''.join(x))
        os.rename(b + e + '.part', b + e)
    open('%s/OPEN.d/w%04d.tsv' % (O, n), 'w').write(''.join(op)); open('%s/TAKEN.d/w%04d.tsv' % (O, n), 'w').write(''.join(tak)); open('%s/TASKS.d/w%04d.txt.part' % (O, n), 'w').write(''.join(t[0] + '\n' for t in ts)); os.rename('%s/TASKS.d/w%04d.txt.part' % (O, n), '%s/TASKS.d/%s%04d.txt' % (O, 'w' if tak else 'e', n))
    return len(tak), len(op), len(need)
if __name__ == '__main__':
    with mp.get_context('fork').Pool(NP) as P:
        W2 = [t for t in P.map(ready, W, chunksize=8) if t]; use = W2 if LAST else W2[:len(W2) // G * G]; J = [(n0 + i // G, use[i:i + G]) for i in range(0, len(use), G)]; R = P.map(one, J, chunksize=1)
    print('tasks back', len(there), 'taken before', len(taken), 'new and whole', len(W2), 'of', len(W), 'packs', len(J), 'numbers', n0, 'to', n0 + len(J) - 1, 'lifts written', sum(r[0] for r in R), 'open', sum(r[1] for r in R), 'asked', sum(r[2] for r in R))
