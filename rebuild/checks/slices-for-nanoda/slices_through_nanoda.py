#!/usr/bin/env python3
"""slices_through_nanoda.py: every step of logic of a list of modules through a second kernel (nanoda), the closed equations of Booleans cut out and listed.

  slices_through_nanoda.py WORK LIST BELOW PLANT OUT.tsv [--procs=8] [--group=200] [--own=32] [--part=2000] [--maxterms=80000000] [--first=6000000] [--limit=900] [--mem=45] [--sha] [--whole]

LIST: module TAB place, neighbours side by side (landing folders). BELOW: module TAB place, everything below them (more does no harm). PLANT: folder with these modules (.olean); no module of the last table has one of these names. WORK: a new folder in memory.
For every part of LIST one exporter (slice_logic, --jobs) writes slices of up to --group modules and up to --own MB of their files out of one landing folder (small folders share a slice; a part holds up to --part modules and eight times --own MB); every slice goes to nanoda as soon as it is written, one thread, a ceiling of 60 GB and --limit seconds; then the slice is emptied. While nanoda reads a slice above 20 MB the writer stands still, and above --mem GB of memory (file pages aside) no writer goes on but two.
A slice that would hold more than --first terms is not written; its modules go, up to 60 together, into slices once more in which definitions of OTHER modules above 2,000 terms stand by their type only (way types). That asks more, not less: the logic then holds whatever these definitions say.
A slice counts when nanoda ends with 0, says "Checked N declarations with no errors" and N is the number of constants that the exporter has written. It does not count either when the writer has no line for one of its modules, or when an axiom stands in it that is not propext, Classical.choice or Quot.sound (AXIOM, by name; borrowed theorems and cut equations are no axioms in this sense). A slice that does not count otherwise is no word on its modules: each of them is asked alone, with up to --maxterms terms, (1) in the same form, (2) whole, nothing cut out, (3) in the same form with definitions of other modules above 2,000 terms by their type only (way thin). A module that was refused with every definition in full, or that rests on a further axiom, keeps this word and is not asked in the shortened form. The shortened form can only bring a yes: when it is rejected, that says nothing about the module, and its line says NO ANSWER. The last word stands in its line.
--whole: every module alone and whole, computations and all; what has no answer so (time, memory, size) is asked once more with definitions of other modules above 2,000 terms by their type only, and there too only a yes counts.
In front of and behind every exporter process, also of those that ask modules alone, stand planted modules (PF, PZ below); each must come out as it must, else no module of this process counts (NO ANSWER, plants of the part). By name: PFalse (a theorem that says False), Self and Cir (theorems that prove themselves), NPos (a type that is not positive), LvB (a level at Bool where a computation is cut out): REFUSED by nanoda. PAx (an axiom of its own), Sry (the library's sorryAx): AXIOM. StrC (a constructor whose type is not declared there), CC (a theorem with the name of a constructor of AA), BB (another type of the same name as AA's), SHY (declares again, with another value, a constant of SHX that it imports), TW2 and TV2 (a definition of the same name as TW1's with another value, and its user): not written. PGood, AA, SHX, TW1, TV1 and PNoCut accepted. PCutF, a statement that is false over today's PCut0: accepted with exactly one equation, whose sum is known: this pass says nothing about the equations (a process that cuts nothing out must refuse it).
OUT.tsv, one line a module: module, sha256 of its file (with --sha), bytes, constants that it declares, of these left out (unsafe, partial), theorems, definitions, axioms, equations cut out, 16 digits over these equations, way (ok | types | alone | alone_after_REFUSED | whole | thin | REFUSED | AXIOM | NO ANSWER | NOT WRITTEN), slice or words. alone_after_REFUSED: the slice with whole definitions was refused by nanoda, the module alone was not; a refusal of a slice of the way types is named in the words only. Last lines begin with #.
OUT.tsv.heads: the function at the head of the equations that were cut out (when it is one of the library, the functions of our own that stand first below it), number of equations, one module.
Environment: BASE (what is loaded as a whole in front, Mathlib unless it is set; Init for modules that import only Lean's own library), SLICE (exporter), SLICEX (more arguments for it), ASKD (helper), NANODA, LEAN_PATH (library), PATH with lean.
"""
import sys, os, re, glob, json, hashlib, subprocess, time, threading, resource, collections, signal
from concurrent.futures import ThreadPoolExecutor
O = dict(a[2:].split('=', 1) if '=' in a else (a[2:], '1') for a in sys.argv[1:] if a.startswith('--')); W, LIST, BELOW, PLANT, OUT = [a for a in sys.argv[1:] if not a.startswith('--')]
P, G, PART, MOST, LIM, FIRST, MEM, OWN = (int(O.get(k, d)) for k, d in (('procs', 8), ('group', 200), ('part', 2000), ('maxterms', 80000000), ('limit', 900), ('first', 6000000), ('mem', 45), ('own', 32))); T0 = time.time(); W = os.path.abspath(W); os.makedirs(W); PLANT = os.path.abspath(PLANT); WH = 'whole' in O; CUT = [] if WH else ['--cut']; G = 1 if WH else G
SLICE, ASKD, NAN = os.environ['SLICE'], os.environ['ASKD'], os.environ.get('NANODA', 'nanoda_bin')
def say(*x): print(time.strftime('%H:%M:%S', time.gmtime()), *x, flush=True)
L = [l.rstrip('\n').split('\t')[:2] for l in open(LIST, encoding='utf-8')]; place = dict(L); assert len(place) == len(L), 'a module stands twice in LIST'
PF = ('PFalse', 'PAx', 'PGood', 'Sry', 'LvB', 'StrC', 'AA', 'BB', 'CC', 'Self', 'Cir', 'NPos', 'SHX', 'SHY', 'TW1', 'TV1', 'TW2', 'TV2', 'PCutF', 'PNoCut'); PZ = ('PFalse', 'PAx', 'PGood', 'Self', 'NPos', 'CC', 'TV2', 'PCutF'); PL = PF + ('PCut0',)
if '--skip' in os.environ.get('SLICEX', ''): sys.exit('--skip is not allowed: a module without a file would count as empty')
with open(W + '/table.tsv', 'w', encoding='utf-8') as f:
    for m in ('PBase',) + PL: assert m not in place, m; f.write('%s\t%s/%s.olean\n' % (m, PLANT, m))
    for m, p in L: f.write('%s\t%s\n' % (m, p))
    for l in open(BELOW, encoding='utf-8'):
        if l.split('\t', 1)[0] not in place: f.write(l if l.endswith('\n') else l + '\n')
ASK = '%s %s/table.tsv %s/index 4' % (ASKD, W, W); subprocess.run(['sh', '-c', ASK + ' < /dev/null'], check=True, stderr=subprocess.DEVNULL)
# parts and slices: a slice holds modules of one folder; folders below a quarter of --group share one
def size(x):
    try: return x[0], os.path.getsize(x[1])
    except OSError: return x[0], 0
with ThreadPoolExecutor(16) as X: SZ = dict(X.map(size, L))
OWN <<= 20; fold = collections.OrderedDict()
for m, p in L: fold.setdefault(p.rsplit('/', 1)[0], []).append(m)
def pack(xs, n, b, num, byt):
    """xs in order, cut into heaps of up to n (num) and up to b bytes (byt), at least one x in each"""
    out = []; cur = []; c = z = 0
    for x in xs:
        if cur and (c + num(x) > n or z + byt(x) > b): out.append(cur); cur = []; c = z = 0
        cur.append(x); c += num(x); z += byt(x)
    return out + [cur] if cur else out
one1 = lambda m: 1; slices = []; small = []
for d, ms in fold.items():
    if len(ms) * 4 < G and not WH: small += ms; continue
    k = (len(ms) + G - 1) // G; slices += pack(ms, (len(ms) + k - 1) // k, OWN, one1, SZ.get)
slices += pack(small, G, OWN, one1, SZ.get)
parts = pack(slices, PART, 8 * OWN, len, lambda s: sum(SZ[m] for m in s)); assert sorted(m for q in parts for s in q for m in s) == sorted(place), 'the parts do not hold every module once'
say('modules %d in %d folders, table %d rows, slices %d, parts %d' % (len(L), len(fold), sum(1 for _ in open(W + '/table.tsv', 'rb')), len(slices), len(parts)))
THREE = ('propext', 'Classical.choice', 'Quot.sound'); CNT = collections.Counter(); LOCK = threading.Lock(); LINES = {}; BADPLANT = []; CPU = [0.0, 0.0]; BIG = [0, 0]
CG = '/sys/fs/cgroup' + open('/proc/self/cgroup').read().strip().split('::')[-1]; RUN = [0]; HEAVY = threading.Semaphore(4)
def used():
    """GB of memory of this unit, file pages aside"""
    try: d = dict(l.split() for l in open(CG + '/memory.stat')); return (int(d['anon']) + int(d['shmem'])) / 1e9
    except (OSError, KeyError): return 0.0
def room():
    """waits while the unit holds more than --mem GB, as long as two others are at work"""
    while True:
        with LOCK:
            if RUN[0] < 2 or used() < MEM: RUN[0] += 1; return
        time.sleep(1)
def rest():
    with LOCK: RUN[0] -= 1
def nano(f, n):
    """nanoda over one slice that says n constants: ('ok', '') | ('REFUSED', words) | ('NO ANSWER', words)"""
    c = f + '.json'; json.dump({'export_file_path': f, 'use_stdin': False, 'unpermitted_axiom_hard_error': False, 'unsafe_permit_all_axioms': True, 'nat_extension': True, 'string_extension': True, 'num_threads': 1, 'pp_declars': [], 'print_axioms': False, 'print_success_message': True}, open(c, 'w'))
    def lim(): resource.setrlimit(resource.RLIMIT_AS, (60 << 30, 60 << 30)); resource.setrlimit(resource.RLIMIT_CORE, (0, 0)); resource.setrlimit(resource.RLIMIT_STACK, (resource.RLIM_INFINITY, resource.getrlimit(resource.RLIMIT_STACK)[1]))
    try: r = subprocess.run([NAN, c], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=LIM, preexec_fn=lim)
    except subprocess.TimeoutExpired: return 'NO ANSWER', 'nanoda, %d s' % LIM
    w = r.stdout.decode(errors='replace'); g = re.fullmatch(r'Checked (\d+) declarations with no errors', (w.strip().split('\n') or [''])[-1].strip())
    if r.returncode == 0 and g: return ('ok', '') if int(g[1]) == n else ('NO ANSWER', 'nanoda has checked %s constants, %d were written' % (g[1], n))
    w = ' '.join(w.split())[-300:]
    if re.search(r'exceeds 31-bit capacity|expected u16', w): return 'NO ANSWER', 'the slice is beyond a limit of nanoda itself: ' + w          # more than 2^31 terms; a definition of height above 65,535
    if r.returncode in (101, 1) and ('panicked' in w or 'Error' in w) and 'memory allocation' not in w: return 'REFUSED', w
    return 'NO ANSWER', 'code %s %s' % (r.returncode, w)
def read(d, s):
    """what the exporter says of the modules of one slice"""
    eq = collections.defaultdict(list); R = {}
    if os.path.exists('%s/%s.cuts' % (d, s)):          # not there when nothing was to be cut out
        for l in open('%s/%s.cuts' % (d, s), encoding='utf-8'): p = l.rstrip('\n').split('\t'); eq[p[0]] += [int(x) for x in p[2].split()]
    for l in open('%s/%s.mods' % (d, s), encoding='utf-8'):
        p = l.rstrip('\n').split('\t'); a = sorted(eq.get(p[0], [])); assert len(a) == int(p[6]), (s, p[0]); R[p[0]] = p[1:7] + [hashlib.sha256('\n'.join(map(str, a)).encode()).hexdigest()[:16] if a else '-']
    return R, [l.rstrip('\n') for l in open('%s/%s.ax' % (d, s), encoding='utf-8')]
def export(tag, jobs, more, most):
    """one exporter over jobs = [(slice, modules)], slices of at most `most` terms, nanoda behind it; yields (slice, modules, word, words, lines of the modules)"""
    d = '%s/%s' % (W, tag); jf = d + '.jobs'
    with open(jf, 'w', encoding='utf-8') as f:
        for s, ms in jobs:
            for m in ms: f.write('%s\t%s\n' % (s, m))
    want = dict(jobs); seen = set(); had = set(); e = open(d + '.err', 'wb')
    def lim(): resource.setrlimit(resource.RLIMIT_CORE, (0, 0)); resource.setrlimit(resource.RLIMIT_STACK, (resource.RLIM_INFINITY, resource.getrlimit(resource.RLIMIT_STACK)[1]))
    room(); p = subprocess.Popen([SLICE, 'each', d, '--lazy', '--base=' + os.environ.get('BASE', 'Mathlib'), '--ask=' + ASK, '--jobs=@' + jf, '--maxterms=%d' % most, '--keepopen=6000'] + os.environ.get('SLICEX', '').split() + more, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=e, preexec_fn=lim)
    for l in p.stdout:
        s, _, r = l.decode(errors='replace').rstrip('\n').partition('\t')
        b = s.split('~')[0]
        if b not in want or not r or s in seen: continue
        ms = want[b] if s == b else [x.rstrip('\n') for x in open('%s/%s.list' % (d, s), encoding='utf-8')]; assert set(ms) <= set(want[b]) and not had & set(ms) or b[:2] in ('a.', 'z.'), s
        seen.add(s); had.update(ms); f = '%s/%s.ndjson' % (d, s); g = re.match(r'in all (\d+) constants for the kernel', r)
        if not g: yield s, ms, 'NOT WRITTEN', r[:300], {}; continue
        z = os.path.getsize(f); large = z > 20 << 20
        if large: p.send_signal(signal.SIGSTOP)
        w, t = nano(f, int(g[1]))
        with LOCK: CNT['slices'] += 1; CNT['constants'] += int(g[1]); CNT['MB'] += z // 1000000; BIG[0] = max(BIG[0], z)
        open(f, 'w').close()
        if large:
            if used() > MEM: rest(); room()
            p.send_signal(signal.SIGCONT)
        R, ax = read(d, s); ax = [a for a in ax if a not in THREE]; no = [m for m in ms if m not in R]
        if w == 'ok' and ax: w, t = 'AXIOM', ' '.join(ax)[:300]
        if w == 'ok' and no: w, t = 'NOT WRITTEN', 'the writer has no line for ' + ' '.join(no)[:200]
        yield s, ms, w, t, R
    p.wait(); rest(); e.close(); w = ' '.join(open(d + '.err', errors='replace').read().split())[-300:]
    for s, ms in jobs:
        ms = [m for m in ms if m not in had]
        if ms: yield s, ms, 'NOT WRITTEN', 'the exporter ended with %s: %s' % (p.returncode, w), {}
RANK = ('NOT WRITTEN', 'NO ANSWER', 'AXIOM', 'REFUSED')          # the word that stays when several tries fail
def put(ms, R, way, words):
    with LOCK:
        for m in ms: LINES[m] = (R.get(m, ['-'] * 7), way, words)
        CNT[way] += len(ms)
def plants(k): return [('%s.%s' % (k, m), [m]) for m in (PF if k == 'a' else PZ)]
def right(s, w, t, R, cut):
    """did this planted module come out as it must? cut: this process cuts the equations out"""
    m = s.split('.')[1]; r = R.get(m)
    if m in ('PFalse', 'Self', 'Cir', 'NPos'): return w == 'REFUSED'
    if m == 'LvB': return w == 'REFUSED' and r[5] == '0'
    if m == 'PGood': return w == 'ok' and r[4] == '0' and (int(r[5]) > 0) == cut
    if m == 'AA': return w == 'ok' and r[0] == '3'
    if m in ('TW1', 'SHX'): return w == 'ok' and r[5] == '0'
    if m == 'TV1': return w == 'ok' and r[5] == ('1' if cut else '0')
    if m == 'PNoCut': return w == 'ok' and r[:6] == ['2', '0', '2', '0', '0', '0']
    if m == 'PCutF': return w == 'REFUSED' if not cut else w == 'ok' and r[5] == '1' and (os.environ.get('KEY') or r[6] == '2c9bd0db1746b1fe')
    if m == 'PAx': return w == 'AXIOM' and t == 'PAx.extra' and r[4] == '1'
    if m == 'Sry': return w == 'AXIOM' and t == 'sorryAx' and r[4] == '0'
    return w == 'NOT WRITTEN' and all(x in t for x in {'StrC': ('Nat.third',), 'CC': ('Dup',), 'BB': ('Dup', 'two contents'), 'SHY': ('shk', 'two contents'), 'TW2': ('twm', 'two contents'), 'TV2': ('twm', 'two contents')}[m])
NP = len(PF) + len(PZ); HEADS = {}; ODD = []
def heads(d, s):
    """the lists beside a slice that counts"""
    with LOCK:
        for l in open('%s/%s.heads' % (d, s), encoding='utf-8'):
            a, b, k, m = l.rstrip('\n').split('\t'); q = HEADS.setdefault((a, b), [0, m]); q[0] += int(k)
        ODD.extend(l.rstrip('\n') for l in open('%s/%s.odd' % (d, s), encoding='utf-8'))
def run(i, tag, jobs, more, most):
    """one process with its planted modules: (what came out, are the planted modules as they must be)"""
    good = 0; out = []
    for x in export(tag, plants('a') + jobs + plants('z'), more, most):
        if x[0][:2] in ('a.', 'z.'):
            ok = bool(right(x[0], x[2], x[3], x[4], '--cut' in more)); good += ok
            if not ok: say('PLANTED', tag, x[0], x[2], x[3][:160], x[4])
        else: out.append(x)
    if good != NP:
        with LOCK: BADPLANT.append('%s: %d of %d' % (tag, good, NP))
    return out, good == NP
def said(t): return 'no answer in %d s' % LIM if t == 'nanoda, %d s' % LIM else t[:160]
def one(i):
    alone = []; big = []; first = {}; full = {}; jobs = [('s%05d_%03d' % (i, j), ms) for j, ms in enumerate(parts[i])]; out, fine = run(i, 'p%05d' % i, jobs, CUT, MOST if WH else FIRST)
    for s, ms, w, t, R in out:
        if not fine: put(ms, R, 'NO ANSWER', 'plants of part %d not as they must' % i)
        elif w == 'ok': put(ms, R, 'ok', s); heads('%s/p%05d' % (W, i), s)
        elif w == 'NOT WRITTEN' and '(--maxterms)' in t and not WH: big += [('t%05d_%03d_%03d' % (i, len(big), k), ms[k:k + 60]) for k in range(0, len(ms), 60)]
        else:
            alone += ms; first.update((m, '%s %s: %s' % (s, w, t[:160])) for m in ms); say('SLICE', s, len(ms), 'modules:', w, t[:200])
            if WH: full.update((m, (w, 'in full: ' + said(t), R)) for m in ms)
    # slices that were too large: once more, large definitions of other modules by their type only
    if big:
        tag = 'p%05d_types' % i; out, fine = run(i, tag, big, ['--cut', '--thin=2000'], MOST)
        for s, ms, w, t, R in out:
            if not fine: w, t = 'NO ANSWER', 'plants of %s not as they must' % tag
            if w == 'ok': put(ms, R, 'types', s); heads('%s/%s' % (W, tag), s)
            else: alone += ms; first.update((m, '%s, by types, %s: %s' % (s, w, t[:160])) for m in ms); say('SLICE', s, len(ms), 'modules, by types:', w, t[:200])
    # one by one: the same form, whole, thin
    last = {m: full.get(m, ('NOT WRITTEN', '', {})) for m in alone}
    for k, (way, more) in enumerate((('thin', ['--thin=2000']),) if WH else (('alone', ['--cut']), ('whole', []), ('thin', ['--cut', '--thin=2000']))):
        if way == 'thin':          # refused, or resting on a further axiom, with every definition in full: that is the last word
            for m in [m for m in alone if last[m][0] in ('REFUSED', 'AXIOM')]: alone.remove(m); put([m], last[m][2], last[m][0], last[m][1]); say(last[m][0], m, last[m][1][:300])
        if not alone: break
        left = []; tag = 'p%05d_%s' % (i, way)
        with HEAVY: out, fine = run(i, tag, [('m%06d' % j, [m]) for j, m in enumerate(alone)], more, MOST)
        for s, ms, w, t, R in out:
            m = ms[0]
            if not fine: w, t = 'NO ANSWER', 'plants of %s not as they must' % tag
            if w == 'ok':
                put(ms, R, 'alone_after_REFUSED' if way == 'alone' and ' REFUSED: ' in first[m] and ', by types,' not in first[m] else way, ('its slice ' + first[m] + ('; ' + last[m][1] if last[m][1] else ''))[:600])
                if way != 'whole': heads('%s/%s' % (W, tag), s)
            else:
                left += ms
                if way == 'thin' and w == 'REFUSED':          # says nothing about the module; was its first slice, with other modules in it, refused with every definition in full, that refusal stands
                    hard = ' REFUSED: ' in first[m] and ', by types,' not in first[m]
                    last[m] = ('REFUSED', 'its slice ' + first[m] + '; ' + last[m][1], R or last[m][2]) if hard else ('NO ANSWER', (last[m][1] + '; ' if last[m][1] else '') + 'the shortened form was rejected, which says nothing about the module', R or last[m][2])
                elif RANK.index(w) >= RANK.index(last[m][0]): last[m] = (w, (last[m][1] + ' | ' if last[m][1] else '') + way + ': ' + said(t), R or last[m][2])
        alone = left
    for m in alone: put([m], last[m][2], last[m][0], last[m][1]); say(last[m][0], m, last[m][1][:300])
    if (i + 1) % 10 == 0: say('part', i + 1, 'of', len(parts))
with ThreadPoolExecutor(P) as X: list(X.map(one, range(len(parts))))
def shab(p):
    try:
        with open(p, 'rb') as f: b = f.read()
        return hashlib.sha256(b).hexdigest(), len(b)
    except OSError as e: return 'NOT READ', -1
with ThreadPoolExecutor(P) as X, open(OUT, 'w', encoding='utf-8') as f:
    H = X.map(lambda x: shab(x[1]), L) if 'sha' in O else ((('-'), '-') for _ in L)
    for (m, p), (h, b) in zip(L, H):
        R, way, words = LINES.get(m, (['-'] * 7, 'NO LINE', '')); f.write('\t'.join([m, h, str(b)] + R + [way, words.replace('\t', ' ')]) + '\n')
    u = resource.getrusage(resource.RUSAGE_CHILDREN); t = '# modules %d, ok %d, types %d, alone %d, alone_after_REFUSED %d, whole %d, thin %d, REFUSED %d, AXIOM %d, NO ANSWER %d, NOT WRITTEN %d, without a line %d; parts %d, planted modules not as they must in %d; slices %d, constants %d, %d MB, largest slice %d MB; processor s %.0f, by the clock %.0f' % (len(L), CNT['ok'], CNT['types'], CNT['alone'], CNT['alone_after_REFUSED'], CNT['whole'], CNT['thin'], CNT['REFUSED'], CNT['AXIOM'], CNT['NO ANSWER'], CNT['NOT WRITTEN'], len(L) - len(LINES), len(parts), len(BADPLANT), CNT['slices'], CNT['constants'], CNT['MB'], BIG[0] // 1000000, u.ru_utime + u.ru_stime, time.time() - T0)
    f.write(t + '\n'); say(t[2:])
    for b in BADPLANT: f.write('# PLANTED ' + b + '\n'); say('PLANTED', b)
    f.write('# constants with a part cut in their name: %d\n' % len(ODD)); f.writelines('# ODD ' + x + '\n' for x in ODD[:200])
with open(OUT + '.heads', 'w', encoding='utf-8') as f: f.writelines('%s\t%s\t%d\t%s\n' % (a, b, k, m) for (a, b), (k, m) in sorted(HEADS.items(), key=lambda x: -x[1][0]))
none = CNT['NO ANSWER'] + CNT['NOT WRITTEN']; bad = BADPLANT or len(LINES) != len(L) or CNT['REFUSED'] or CNT['AXIOM']; odd = CNT['alone_after_REFUSED']
say('THE RUN IS ' + ('NOT WELL' if bad else 'WELL BUT %d MODULES WITHOUT A WORD' % none if none else 'WELL BUT %d ALONE AFTER A REFUSED SLICE' % odd if odd else 'WELL')); sys.exit(5 if bad else 4 if none else 3 if odd else 0)
