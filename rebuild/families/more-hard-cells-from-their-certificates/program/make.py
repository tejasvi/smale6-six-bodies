"""make.py FOLDER RUN OUT [NAME ..]   writes Lean texts below OUT/<package>/<file>.lean
NAME = a module (PHEO1608.E0001ayK04), a package (PHEO1608), blocks FROM-TO of the index (0-11), or all.  With a module only this file is written, unless GROUP=1: then all files of its place.
JOBS = number of processes (all processors); CHECK=1: nothing is written, the sums are compared with NEUTRAL_SUMS.tsv.zst"""
import hashlib, json, multiprocessing as MP, os, re, subprocess, sys, time

FOLDER, RUN, OUT = sys.argv[1:4]; WANT = sys.argv[4:]; CHECK = os.environ.get('CHECK') == '1'; CE = NU = TB = JO = None; PAR = {}


def init():
    """programs and tables, before the processes are made: they share this memory"""
    global CE, NU, TB, JO
    os.environ['CELLS_ROOT'] = os.path.join(RUN, 'chain'); os.environ.update({k: '1' for k in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS')}); av = list(sys.argv); sys.argv = av[:1]
    import cells, joins, placenum, tables
    sys.argv = av; CE, NU, JO = cells, placenum, joins; TB = tables.Tables(FOLDER); TB.load()


def parent(n):
    if n not in PAR:
        if len(PAR) > 60: PAR.clear()
        r = TB.certificate(n)
        if r: z = r[7]; r = NU.Parent(dict(kit=dict(W=r[1]), orders=dict(cdeg=r[2], ydeg=r[3]), box=dict(pc=r[4], h=r[5]), seed=dict(x0=[r[6][i:i + 2] for i in range(0, 12, 2)], Y0=[[z[12 * i + 2 * j:12 * i + 2 * j + 2] for j in range(6)] for i in range(6)]), cP=r[8] if len(r) > 8 else None))
        PAR[n] = r
    return PAR[n]


def split(m):
    """[(group, ending)]: what the name of a module can mean; E3dd = group E3dd, or definitions (d) of the long file E3d"""
    q = re.fullmatch(r'([A-Z]+\d+\.E\d+[a-z]*(?:s\d+)?)([A-Z][A-Za-z0-9]*)?', m), re.fullmatch(r'([A-Z]+\d+\.E\d+[a-z]*?)(d|[eq]\d+|Jd|Jq\d+)', m); return [(a[1], a[2] or '') for a in q if a]


def group(a):
    """one group: [(module, sum or fault)]"""
    line, only = a; e = json.loads(line); M = e[0]
    try: o = {k: v if isinstance(v, str) else JO.write(M + k, *v) for k, v in e[1].items() if only is None or k in only} if len(e) == 2 else CE.expand_group(e, TB.form, parent, only)
    except Exception as x: return [(M, 'FAULT %r' % x)]
    R = []
    for k, t in o.items():
        if only is not None and k not in only: continue
        b = t.encode(); R.append((M + k, hashlib.sha256(b).hexdigest()))
        if not CHECK:
            p, n = M.split('.'); d = os.path.join(OUT, p); os.makedirs(d, exist_ok=True); f = os.path.join(d, n + k + '.lean'); q = os.path.join(d, '.%s.part%d' % (n + k, os.getpid()))
            with open(q, 'wb') as g: g.write(b)
            os.replace(q, f)                                   # one step: several calls may write into the same OUT
    return R


def main():
    init(); T = TB; J = []; t0 = time.time()
    for w in WANT or ['all']:
        if w == 'all': J += [(k, None, None) for k in T.blocks()]
        elif re.fullmatch(r'\d+-\d+', w): a, b = map(int, w.split('-')); J += [(k, None, None) for k in range(a, min(b + 1, len(T.I)))]
        else: J += [(k, w, w) for k in T.blocks(w.split('.')[0])]

    def parts(l):
        """a large group (up to 1,611 files) goes to several processes"""
        e = json.loads(l) if l.count('"K') + l.count('"P') + l.count('"q') > 60 else []; E = [f[0] for f in e[3]] if len(e) > 2 else []
        if not E: yield l, None
        for i in range(0, len(E), 40): yield l, E[i:i + 40]

    def feed():
        for k, w, _ in J:
            for M, l in T.block(k).items():
                if w is None or M.split('.')[0] == w: yield from parts(l)
                elif '.' in w and (b := [b for a, b in split(w) if a == M]) and (e := json.loads(l)) and (b := [x for x in b if x in ([f[0] for f in e[3]] if len(e) > 2 else e[1])]): yield l, None if os.environ.get('GROUP') == '1' else b
    S = {}
    if CHECK: S = dict(l.split('\t') for l in subprocess.run(['zstd', '-dcq', os.path.join(FOLDER, 'NEUTRAL_SUMS.tsv.zst')], capture_output=True, text=True).stdout.splitlines())
    n = bad = 0; seen = set(); one = len(WANT) == 1 and '.' in WANT[0]; jobs = 1 if one else int(os.environ.get('JOBS', os.cpu_count()))
    if one: it = map(group, feed()); P = None
    else: P = MP.get_context('fork').Pool(jobs, maxtasksperchild=400); it = P.imap_unordered(group, feed())
    for R in it:
        for m, h in R:
            n += 1; seen.add(m); f = h.startswith('FAULT') or CHECK and S.get(m) != h; bad += f
            if f or CHECK and os.environ.get('LIST') == '1': print(m, h if not f or h.startswith('FAULT') else 'OTHER SUM', sep='\t', flush=True)
    if P: P.terminate()
    if CHECK and (WANT or ['all']) == ['all']:
        for m in sorted(set(S) - seen): bad += 1; print(m, 'NOT WRITTEN', sep='\t', flush=True)
    print('files', n, 'faults', bad, '%.0f seconds' % (time.time() - t0), file=sys.stderr)
    if n == 0: print('no such module or package in this folder', file=sys.stderr)
    sys.exit(1 if bad or not n else 0)


if __name__ == '__main__': main()
