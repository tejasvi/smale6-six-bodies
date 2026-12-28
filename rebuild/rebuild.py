#!/usr/bin/env python3
"""rebuild.py: makes files of the proof again, together with everything below them, and compares them with ours.

  python3 rebuild.py fetch lists --lists LISTS            bring the lists of the whole proof into the folder LISTS (some 19 GB); you can also download them by hand
  python3 rebuild.py plan  OUT NAME [NAME ..] | @FILE    which files are needed, in which order, and where the text of each one comes from; texts that a program reads and that do not lie
                                                          below its file are added (INPUTS.tsv of its folder, fifth field): they are written and not compiled
  python3 rebuild.py fetch OUT                            bring the packs of texts and the large tables that the plan needs; `fetch families/NAME` brings the tables of one folder
  python3 rebuild.py texts OUT                            write the Lean texts of the plan (out of library/ and the packs in texts/, or by the programs in families/) and compare their sums; an assembled file has no text, `build` makes it
  python3 rebuild.py build OUT --lake DIR [--jobs N]      compile them, each as soon as its imports are there, and compare every file with ours
  python3 rebuild.py report OUT                           what came out

OUT is an empty folder. NAME is the name of a module as in the lists; @FILE is a file with one name a line. --lake DIR is a folder in which Mathlib is ready (run `lake exe cache get` in
../statement); in its place --lean PROGRAM and --lean-path FOLDER:FOLDER name Lean and the compiled Mathlib directly. The lists files.*, imports.* and compare.* are looked for in the folder
that --lists names (default ../files). For the whole proof `plan` needs about 25 GB of memory and some ten minutes. A step that was broken off can be called again; what is there stays.

What Lean accepts is proved, whoever made the file, as long as its text does not switch the kernel's check off and uses neither `sorry` nor an axiom of its own nor a calculation by compiled code (`native_decide`). Lean lets
such texts pass; `build` looks for them in every file that is not ours to the last constant. The comparison only says whether it is our file, in up to four steps (the word in OUT/RESULT.tsv):
  FILE         the file has the sum that it had when Lean wrote it for us
  STORED       after storing it with the program in checks/stored-form it has the published sum of the file that we keep
  CONTENT      all constants have the same names, statements and values (sums of the content; a file with a stored warning or a changed comment can only come this far)
  STATEMENTS   it states the same theorems and axioms as ours, with the same definitions where a statement of the file names them; its proofs and its other definitions can differ (files
               whose numbers were searched anew)
  ACCEPTED     Lean accepts it; it differs in more, or there is nothing to compare it with
               (a file with one of the last two words is also asked for `sorry`, for axioms of its own and for calculations by compiled code, which Lean lets pass: with any of them it is FAILED)
  NO THEOREM   it would be ACCEPTED, but a search that Lean started while it compiled the file left a part open (`PART .. OPEN` in what Lean wrote), the file has no theorem of that name, and
               ours has (OPEN_IN_OURS, below); a file above it that Lean then refuses is LEFT OUT. A file compiled with the form of FORMS_BY_FILE is compiled once more with the starter
               under its own name before it is called so, and the next call of `build` asks it again
  FAILED       Lean does not accept it
  STOPPED      Lean did not come to the end, and nothing is said about the file: the time limit (--minutes), too little memory, a full disk; the remark says which. Call `build` again, with fewer
               --jobs or on a machine with more memory: what is there stays, only the rest is tried again
  LEFT OUT     something below it is missing
Search programs: some texts start a program while Lean compiles them (folders with program/starters/STARTERS.tsv). Where program/starters/FORMS_BY_FILE.tsv.zst of such a folder names the form
with which our file was made (file, variable, starter, form), `build` sets that variable of the environment, which the command reads before it looks beside itself, to the form, if it lies
there as PACKAGE/NAME.FORM.sh (put_planners.sh lays it so); otherwise the command takes the starter under its own name. program/starters/OPEN_IN_OURS.tsv.zst of the folder (file, theorem)
names the parts that our own files lack as well. Where a part was left open, Lean's words stay beside the compiled file as NAME.olean.txt.
OUT/RESULT.tsv: name, word, seconds, processor seconds, largest memory in MB, remark ("with large limits": with its usual options Lean stopped at a limit of its own, stack, depth of
recursion or heartbeats, and took the file when it was called once more with large ones; a limit is no part of a proof)."""
import argparse, collections, concurrent.futures, glob, hashlib, http.client, itertools, lzma, os, queue, random, re, shutil, subprocess, sys, tarfile, tempfile, threading, time, urllib.error, urllib.request
HERE = os.path.dirname(os.path.abspath(__file__))
GOOD = ('FILE', 'STORED', 'CONTENT', 'STATEMENTS', 'ACCEPTED')
def die(x): sys.exit('rebuild: ' + x)
def path(n, end): return n.replace('.', '/') + end
def stopped(code, text, limit=''):
    """what ended Lean when it was not the file ('' = Lean judged the file: an error at a place of the text, or an end of its own)"""
    if re.search(r'\.lean:\d+:\d+: error', text): return ''
    if limit: return f'ended after {limit}, the limit of --minutes; '
    m = re.search(r'out of memory|bad_alloc|[Cc]annot allocate memory|[Ff]ailed to create thread|[Nn]o space left on device|[Dd]isk quota exceeded|[Tt]oo many open files|[Rr]esource temporarily unavailable|[Ii]nput/output error|[Ff]ailed to write|[Ff]ailed to create file', text)
    if m: return f'the machine had no more to give ({m.group().strip()}); '
    k = -code if code < 0 else code - 128 if 128 < code < 160 else 0      # bash says 128 + the signal
    return 'ended from outside by signal 9, most often for want of memory; ' if k == 9 else f'ended by signal {k}; ' if k else ''
def sha(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''): h.update(b)
    return h.hexdigest()
def tsv(p):
    with open(p, encoding='utf-8') as f:
        for l in f:
            if l.strip() and not l.startswith('#'): yield l.rstrip('\n').split('\t')

def roots(p):
    """the beginnings (at most twelve letters) of the names that the pattern p can fit, as far as they stand there letter by letter, {''} if none can be read off; only to ask fewer patterns"""
    z, d, out = [[]], 0, set()
    for c in re.findall(r'\\.|\[\^?\]?(?:\\.|[^\]\\])*\]|.', p):
        d += (c == '(') - (c == ')')
        if c == '|' and not d: z.append([])
        else: z[-1].append(c)
    for x in z:
        x = x[1:] if x[:1] == ['^'] else x; k = next((i for i, c in enumerate(x) if not re.fullmatch(r'[A-Za-z0-9_]|\\\.', c)), len(x))
        if k and k < len(x) and x[k] in '?*+{': k -= 1             # the last letter need not be there
        if k: out.add(''.join(c[-1] for c in x[:k])[:12]); continue
        if x[:1] != ['('] or x[1:2] == ['?'] and x[2:3] != [':']: return {''}
        d = 0; e = next((i for i, c in enumerate(x) if not (d := d + (c == '(') - (c == ')'))), len(x))      # a choice at the beginning: the beginnings of its parts
        if x[e + 1:e + 2] and x[e + 1] in '?*+{': return {''}
        out |= roots(''.join(x[3 if x[1:3] == ['?', ':'] else 1:e]))
    return {''} if '' in out else {x for x in out if not any(x != y and x.startswith(y) for y in out)}
OPTION = re.compile(r'\s*(-D\s*[A-Za-z][\w.]*=[^\s;,()?]+|-(?:j|M|T|t)\s*[0-9]+|--?[A-Za-z][^\s;,()?]*|module=[^\s;,()?]+)')
def options(s):
    """the options of Lean at the head of the field; what follows ("?", "stored head changed", a remark) is for the reader and is not given to Lean"""
    z, i = [], 0
    while m := OPTION.match(s, i): z.append(re.sub(r'^(-D|-j|-M|-T|-t)\s+', r'\1', m.group(1))); i = m.end()
    return z
class Map:
    """MAP.tsv: folder, pattern (regular expression for the whole name, or list:FILE = the names in that file of the folder), number of files, way, used by, options, sentence. Every name fits exactly one line."""
    def __init__(self, p): self.by = collections.defaultdict(list); self.names = {}; self.two = {}; self.long = []; self.add(p)
    def add(self, p):
        for r in tsv(p):
            if len(r) != 7: die(f'{p}: a line with {len(r)} fields: {r[:2]}')
            if r[1].startswith('list:') and r[3] == 'texts': continue            # texts are found by the index of their packs
            if r[1].startswith('list:'):
                q = os.path.join(os.path.dirname(os.path.abspath(p)), r[0], r[1][5:])
                if not os.path.exists(q): die(f'{q} is not there, a list of names that the map needs: python3 rebuild.py fetch {r[0]}')
                f = lzma.open(q, 'rt', encoding='utf-8').read() if q.endswith('.xz') else subprocess.run(['zstd', '-dcq'] if q.endswith('.zst') else ['cat'], stdin=open(q, 'rb'), capture_output=True, text=True, check=True).stdout; self.names.update((x.split('\t')[0], r) for x in f.split('\n') if x); continue
            for x in roots(r[1]): self.by[x].append((re.compile(r[1]), r))
        self.long = sorted({len(x) for x in self.by})
    def line(self, n):
        z = [r for k in self.long if k <= len(n) for p, r in self.by.get(n[:k], ()) if p.fullmatch(n)] + ([self.names[n]] if n in self.names else [])
        if len(z) > 1: first = ('program', 'search', 'box', 'assembled', 'library', 'texts'); z.sort(key=lambda r: first.index(r[3]) if r[3] in first else 9); self.two[n] = z      # should not be; plan says at its end how many there are
        return z[0] if z else None
    def kind(self, n): r = self.line(n); return [r[3], r[0], r[5]] if r else ['none', '-', '-']

def zcat(p): return subprocess.Popen(['zstd', '-dcq', '--long=31'], stdin=open(p, 'rb'), stdout=subprocess.PIPE, text=True, encoding='utf-8').stdout      # through the input, here and below: given a name, zstd passes over a symbolic link
def index(a, k):
    """what the lists texts.index and library.index say of the names of the plan: name -> pack in which its text lies"""
    p = os.path.join(a.root, k, k + '.index.tsv.zst')
    if not os.path.exists(p): print(f'{p} is not there'); return {}
    return dict(l.rstrip('\n').split('\t', 1) for l in subprocess.Popen(['bash', '-c', f"'{a.out}/lists' pick '{a.out}/NAMES.txt' <(zstd -dcq < '{p}')"], stdout=subprocess.PIPE, text=True).stdout)
def in_packs(a, N):
    """how many of the names N have a text in a pack"""
    return len(index(a, 'texts').keys() & set(N)) if N and os.path.exists(os.path.join(a.root, 'texts', 'texts.index.tsv.zst')) and os.path.exists(a.out + '/lists') and os.path.exists(a.out + '/NAMES.txt') else 0
def rules(a, d, known={}):
    """fifth field of a line of INPUTS.tsv in the folder d, LEFT -> RIGHT: a file of d whose own name or one of whose direct imports fits LEFT (a regular expression for a whole name) is written out of the texts whose names fit RIGHT, where \\1, \\2 .. stand for what the brackets of LEFT took. Or list:FILE, a table of the folder: name of a file TAB its inputs. For texts that do not lie below the file"""
    if d not in known:
        p = os.path.join(a.root, d, 'INPUTS.tsv'); known[d] = []
        for r in tsv(p) if os.path.exists(p) else ():
            if len(r) > 4 and r[4].strip().startswith('list:'): known[d].append((None, os.path.join(a.root, d, r[4].strip()[5:])))      # a table of the folder: file TAB its inputs, separated by commas
            elif len(r) > 4 and '->' in r[4]:
                x, y = (t.strip() for t in r[4].split('->', 1))
                try: known[d].append((re.compile(x), y))
                except re.error as e: print(f'remark: {p}: the rule {r[4]} is passed over: {e}')
    return known[d]
def last_words(e):
    """what a program of a folder said when it stopped: a Python package or a C header that is missing by its name, else its last words"""
    m = re.search(r"No module named '([\w.]+)'", e); h = re.search(r'fatal error: (\S+): No such file', e); pip = {'flint': 'python-flint'}
    if m: p = m.group(1).split('.')[0]; return f'the Python package {pip.get(p, p)} is missing (python3 -m pip install {pip.get(p, p)}; the README.md of the folder names the version)'
    if h: return f'the header {h.group(1)} is missing, a package of your system brings it (for gmp.h: libgmp-dev on Debian and Ubuntu); the README.md of the folder names what it needs'
    return e.strip()[-300:]
def alone_ok(a, d):
    """the folder d says in INPUTS.tsv that make.sh reads nothing from outside: then it writes every text into an empty folder too"""
    p = os.path.join(a.root, d, 'INPUTS.tsv'); return os.path.exists(p) and [r[0].strip() for r in tsv(p)] == ['none']
def begin(p):
    """the letters with which every name begins that the regular expression p can fit"""
    z, i = [], 0
    while i < len(p):
        c, k = (p[i + 1], 2) if p[i] == '\\' and i + 1 < len(p) and not p[i + 1].isalnum() else (p[i], 1)
        if k == 1 and c in '[](){}.*+?|^$\\': break
        z.append(c); i += k
    if i < len(p) and p[i] in '*?{' and z: z.pop()
    return '' if re.search(r'(?<!\\)\|', re.sub(r'\((?:\\.|[^()])*\)|\[(?:\\.|[^\]])*\]', '', p)) else ''.join(z)
def beside(a, m, R):
    """rows for the texts that programs of the plan read and that do not lie below the files of the plan: they are written and not compiled (eighth field `text only`)"""
    have = {r[1] for r in R}; new, E, asked = R, [], set(); d = next((r[0] for z in m.by.values() for _, r in z if r[3] == 'assembled'), ''); p = os.path.join(a.root, d, 'data', 'sums_and_imports_of_parts.tsv.zst')
    F = (sorted(glob.glob(f'{a.lists}/files.*.tsv.zst')) or sorted(glob.glob(f'{a.lists}/files.*.tsv'))) + ([p] if d and os.path.exists(p) else [])      # the parts of the assembled files stand in no list
    look = lambda f: subprocess.run(['bash', '-c', f"{'zstd -dcq --long=31' if f.endswith('.zst') else 'cat'} < '{f}' | LC_ALL=C grep -F -f '{a.out}/BESIDE.txt'"], stdout=subprocess.PIPE, text=True, encoding='utf-8').stdout
    while new:
        want = collections.defaultdict(set); tables = collections.defaultdict(set)
        for r in new:
            for x, y in rules(a, r[5]) if r[4] in ('program', 'search', 'box') else ():
                if x is None: tables[y].add(r[1]); continue
                for n in [r[1]] + [i for i in r[3].split(',') if i]:
                    t = x.fullmatch(n)
                    if t:
                        w = re.sub(r'\\([1-9])', lambda g: re.escape(t.group(int(g.group(1))) or ''), y)
                        if w not in asked:
                            asked.add(w); b = begin(w)
                            try: w = re.compile(w)
                            except re.error: b = ''
                            if len(b) < 3: print(f'remark: INPUTS.tsv of {r[5]}: {y} is passed over, the names that it fits have no beginning of their own')
                            else: want[b].add(w)
        for y, N in tables.items():
            if not os.path.exists(y): print(f'remark: the table of inputs {y} is not there'); continue
            for n, *i in (l.rstrip('\n').split('\t') for l in (zcat(y) if y.endswith('.zst') else open(y, encoding='utf-8'))):
                for w in i[0].split(',') if n in N and i else ():
                    if w and w not in have and w not in asked: asked.add(w); want[w].add(re.compile(re.escape(w)))
        if not want: break
        size = sorted({len(b) for b in want}); open(a.out + '/BESIDE.txt', 'w', encoding='utf-8').writelines(b + '\n' for b in sorted(want)); new = []
        with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex:
            for t in ex.map(look, F):
                for n, s in (l.split('\t')[:2] for l in t.split('\n') if l):
                    if n not in have and any(w.fullmatch(n) for k in size for w in want.get(n[:k], ())): have.add(n); new.append(['0', n, s, ''] + m.kind(n) + ['text only'])
        E += new
    if E: print(f'{len(E):,} more texts, which programs of the plan read and which do not lie below its files, for instance {[r[1] for r in E[:3]]}: they are written and not compiled')
    return E + R
def guides(a): return sorted(os.path.relpath(p, a.root).rsplit('/', 3)[0] for p in glob.glob(os.path.join(a.root, 'families', '*', 'program', 'starters', 'STARTERS.tsv')))      # folders whose texts start a search program while Lean compiles them; it is no part of a proof, Lean checks what it answers
def planners(a):
    """how the reader gets these programs: the line to type, when their folder has the script for it; with full paths, because the script changes its folder, and first the fetch of the tables of that folder that are not here yet"""
    d = guides(a)[0]; p = os.path.abspath(os.path.join(a.root, d, 'program', 'put_planners.sh')); o = os.path.abspath(a.out) + '/lib'; z = lacking(a, d) if os.path.exists(p) else []
    return (f'`python3 rebuild.py fetch {d}` brings the tables of that folder that are not here yet ({len(z):,}), and then ' if z else '') + (f'`MATHLIB_PACKAGES={os.path.abspath(a.lake) if a.lake else "DIR"}/.lake/packages bash {p} {o} {max(8, a.jobs)}` builds the programs and lays them into {o}' if os.path.exists(p) else f'they are to be built and laid into {o}') + f' ({d}/README.md)'
def forms(a, lib, N):
    """program/starters/FORMS_BY_FILE.tsv.zst (or .tsv) of the folders whose texts start search programs: file TAB variable TAB starter TAB form, the form with which our file was made, where it
    is known, and the variable of the environment that the command of that starter reads before it looks beside itself. For the files of N: variable -> LIB/STARTER.FORM.sh; and how many lines
    were passed over (a variable that is not K40CHART.., a starter or a form with other signs); and OPEN_IN_OURS.tsv.zst (or .tsv) of the same folders, file TAB theorem: the parts whose
    theorem our own compiled file lacks as well (the command writes PART <theorem> OPEN for them too)"""
    z = collections.defaultdict(dict); odd = 0; lack = collections.defaultdict(set)
    lines = lambda p: (l.rstrip('\n').split('\t') for l in (zcat(p) if p.endswith('.zst') else open(p, encoding='utf-8')) if l.strip() and l[0] != '#') if os.path.exists(p) else ()
    for d in guides(a):
        q = os.path.join(a.root, d, 'program', 'starters', 'OPEN_IN_OURS.tsv.zst'); q = q if os.path.exists(q) else q[:-4]
        for r in lines(q):
            if len(r) != 2: odd += 1
            elif r[0] in N: lack[r[0]].add(r[1])
        p = os.path.join(a.root, d, 'program', 'starters', 'FORMS_BY_FILE.tsv.zst'); p = p if os.path.exists(p) else p[:-4]
        if os.path.exists(p) and not os.path.exists(q): print(f'remark: {d}/program/starters/OPEN_IN_OURS.tsv.zst is not there; without it a file that lacks only a part that our own file lacks too is called NO THEOREM')
        for r in lines(p):
            if len(r) != 4 or not (re.fullmatch(r'K40CHART[A-Z0-9]*', r[1]) and re.fullmatch(r'[\w.-]+/[\w.-]+', r[2]) and re.fullmatch(r'[\w.-]+', r[3])): odd += 1
            elif r[0] in N: z[r[0]][r[1]] = os.path.join(lib, r[2] + '.' + r[3] + '.sh')
    return z, odd, lack
def plan(a):
    names = []
    for n in a.names: names += [x.split('\t')[0].strip() for x in open(n[1:], encoding='utf-8') if x.strip()] if n.startswith('@') else [n]
    os.makedirs(a.out, exist_ok=True); again = os.path.exists(a.out + '/PLAN.tsv'); wrong = set()
    if again and not a.packs: die(a.out + ' has a plan already')
    if again:                                                    # --packs on a plan that is there: only what is still missing or has another sum
        if not names: names = [x for x in open(a.out + '/WANTED.txt', encoding='utf-8').read().split('\n') if x]
        x = a.out + '/TEXTS_WITH_ANOTHER_SUM.txt'; wrong = set(open(x, encoding='utf-8').read().split()) if os.path.exists(x) else set()
    here = lambda n: a.out + '/src/' + path(n, '.lean')
    p = a.map or os.path.join(HERE, 'MAP.tsv'); m = Map(p)          # first of all: a fault in the map shows in seconds
    exe = a.out + '/lists'; subprocess.run(['g++', '-O2', '-std=c++17', '-w', '-o', exe, a.source or os.path.join(HERE, '..', 'files', 'lists.cpp')], check=True)
    open(a.out + '/WANTED.txt', 'w', encoding='utf-8').write('\n'.join(names) + '\n'); open(a.out + '/LISTS_AT.txt', 'w', encoding='utf-8').write(os.path.abspath(a.lists) + '\n')      # later steps find the lists without being told once more
    def q(k):                                                    # the parts k.01, k.02 .. of a list as one stream
        z = sorted(glob.glob(f'{a.lists}/{k}.*.tsv.zst')); y = z or sorted(glob.glob(f'{a.lists}/{k}.*.tsv')) or die(f'no lists {k}.* in {a.lists}')
        return '<(cat ' + ' '.join("'" + p + "'" for p in y) + (' | zstd -dc' if z else '') + ')'
    key = '\n'.join(names + [f'{os.path.basename(x)} {os.path.getsize(x)}' for k in ('files', 'imports') for x in sorted(glob.glob(f'{a.lists}/{k}.*'))]) + '\n'; read = a.out + '/ORDER.from'      # out of which names and lists the order was read: a plan that stopped later on need not read them again
    if os.path.exists(a.out + '/ORDER.tsv') and os.path.exists(read) and open(read, encoding='utf-8').read() == key: print('the order of the files is there from an earlier call')
    else:
        os.path.exists(read) and os.remove(read); r = subprocess.run(['bash', '-c', f"'{exe}' order '{a.out}/WANTED.txt' {q('files')} {q('imports')} > '{a.out}/ORDER.tsv'"], capture_output=True, text=True)
        if r.returncode: die(r.stderr.strip())
        print(r.stderr.strip(), flush=True); open(read, 'w', encoding='utf-8').write(key)
    for x in sorted(glob.glob(os.path.join(os.path.dirname(os.path.abspath(p)), 'MAP_*.tsv'))): m.add(x)
    R = [r[:4] + m.kind(r[1]) for r in tsv(a.out + '/ORDER.tsv')]; top = {r[1]: r[5] for r in R if r[4] == 'assembled'}
    if top:                                                      # the parts of the assembled files stand in no list: their names, sums and imports are tables of that folder; they come right before the file that is made from them
        d = next(iter(top.values()))
        if lacking(a, d): print(f'there are assembled files among them; the tables of {d} are brought first', flush=True); tables(a, d)
        d = os.path.join(a.root, d, 'data'); f1, f2 = d + '/parts.tsv.zst', d + '/sums_and_imports_of_parts.tsv.zst'
        for x in (f1, f2): os.path.exists(x) or die(f'{x} is not there: python3 rebuild.py fetch {next(iter(top.values()))}')
        part = {r[0]: r[1].split(',') for r in (l.rstrip('\n').split('\t') for l in zcat(f1)) if r[0] in top}; need = {x for v in part.values() for x in v}
        info = {r[0]: r[1:] for r in (l.rstrip('\n').split('\t') for l in zcat(f2)) if r[0] in need}; S = []
        for r in R:
            if r[1] in part: S += [[r[0], x, *info[x]] + m.kind(x) for x in part[r[1]]]; r = r[:3] + [','.join([x for x in r[3].split(',') if x] + part[r[1]])] + r[4:]
            S.append(r)
        print(f'assembled files {len(top):,}, made from {len(need):,} parts'); R = S
    R = beside(a, m, R); open(a.out + '/NAMES.txt', 'w', encoding='utf-8').writelines(r[1] + '\n' for r in R)
    if glob.glob(a.lists + '/compare.*'):
        e = subprocess.run(['bash', '-c', f"'{exe}' pick '{a.out}/NAMES.txt' {q('compare')} > '{a.out}/COMPARE.tsv'"], capture_output=True, text=True); e.returncode and die(e.stderr.strip())
    lib, txt = index(a, 'library'), index(a, 'texts'); count = collections.Counter(); hole = []; packs = collections.Counter()
    own = os.path.join(a.root, 'TEXT_OPTIONS.tsv.zst'); known = {r[1] for r in R}      # a text or a library file that is found by the index of its pack has no line of the map: its options are the usual ones, or stand in this table (NAME TAB OPTIONS)
    own = {x[0]: x[1] for x in (l.rstrip('\n').split('\t') for l in zcat(own)) if x[0] in known} if os.path.exists(own) else {}
    guide = guides(a); start = []
    with open(a.out + '/PLAN.tsv', 'w', encoding='utf-8') as f:
        for r in R:
            n = r[1]; free = r[4] == 'none'
            if r[5] in guide: start.append(n)
            if n in lib: r[4:6] = ['library', 'library']; w = lib[n]
            elif n in txt and (r[4] in ('none', 'open', 'texts', 'library') or a.packs and r[4] in ('program', 'search', 'box') and (n in wrong or not os.path.exists(here(n)))):      # library: a line of the map with that way whose texts lie in the texts index
                r[4:6] = ['texts', 'texts']; w = txt[n]
                if n in wrong and os.path.exists(here(n)): os.remove(here(n))
            else: w = ''
            if n in own: r[6] = own[n]                            # read from the compile call of this very file: it comes before the line of the map
            elif free and r[4] in ('library', 'texts'): r[6] = '-DElab.async=false'
            for x in w.split(',') if w else (): packs[r[4], x] += 1
            if w: pass
            elif r[4] in ('none', 'open', 'texts', 'library'): hole.append(n)
            count[r[4], r[5]] += 1; f.write('\t'.join(r) + '\n')
    for (w, d), k in sorted(count.items(), key=lambda x: -x[1]): print(f'{k:>10,}  {w:8} {d}')
    P = {n: [n, str(z), s, w] for n, (z, s, g, w) in outside(a).items()}; gone = [(d, x) for d, x in sorted(packs) if not os.path.exists(os.path.join(a.root, d, x))]
    with open(a.out + '/PACKS.tsv', 'w', encoding='utf-8') as f:                       # which packs of texts are needed, and where they lie
        f.write('# folder\tpack\ttexts of the plan in it\tbytes\tSHA-256\taddress at Zenodo\n'); f.writelines('\t'.join([d, x, str(k)] + P.get(x, ['', '-', '-', '-'])[1:4]) + '\n' for (d, x), k in sorted(packs.items()))
    if gone: print(f'{len(gone):,} of the {len(packs):,} packs in {a.out}/PACKS.tsv are not in {a.root}/library and {a.root}/texts yet' + (f', {sum(int(P[x][1]) for _, x in gone) / 1e9:.1f} GB' if all(x in P for _, x in gone) else ''))
    odd = sorted({x for _, x in gone if x not in P})
    if odd: print(f'{len(odd):,} of them have no line in packs.tsv, so that nothing can bring them, for instance {odd[0]}')
    lack = {d: lacking(a, d) for d in sorted({r[5] for r in R if r[4] in ('program', 'search', 'box', 'assembled')})}; lack = {d: z for d, z in lack.items() if z}
    if lack: print(f'{sum(map(len, lack.values())):,} large tables of {len(lack):,} folders are not here yet, {sum(int(r[1]) for z in lack.values() for r in z) / 1e9:.1f} GB (a folder wants all of its tables, also for a single file)')
    if gone or lack: print(f'`python3 rebuild.py fetch {a.out}` brings them')
    none = {d: homeless(a, d) for d in sorted({r[5] for r in R if r[4] in ('program', 'search', 'box', 'assembled')})}; none = {d: z for d, z in none.items() if z}
    if none: d, z = next(iter(none.items())); print(f'{sum(map(len, none.values())):,} tables of {len(none):,} folders are not here, and packs.tsv has no line for the archive that holds them, so that nothing can bring them, for instance {d}/{z[0][0]} in {z[0][3]}')
    if start: print(f'{len(start):,} files of the plan belong to {guide[0]}, for instance {start[0]}: most texts there start a search program while Lean compiles them. Such a program needs compiled library files, so call `build` first; it leaves these files out. Then {planners(a)}, and the next call of `build` takes the files')
    if hole: print(f'{len(hole):,} files have neither a text nor a program in this release, for instance {hole[:3]}; `build` leaves them and what lies above them out')
    if m.two: n, z = next(iter(m.two.items())); print(f'{len(m.two):,} files fit more than one line of MAP.tsv, which should not be; a line with a program is taken before one with texts, else the first, for instance {n}: {z[0][0]} and not {z[1][0]}')
PLACE = 'https://github.com/tejasvi/smale6-six-bodies/releases/download/'
def outside(a):
    """packs.tsv: name of a file that is too large for the repository -> bytes, SHA-256, its release at GitHub or -, its address at Zenodo or -"""
    p = os.path.join(HERE, 'packs.tsv'); p = os.path.join(a.root, 'packs.tsv') if not os.path.exists(p) else p; return {r[0]: (int(r[1]), r[2], r[3], r[4]) for r in tsv(p)} if os.path.exists(p) else {}
def get(a, name, to, seen={}):
    """one file of packs.tsv into the folder `to`: from --from (a folder or an address), else from the release at GitHub, else from Zenodo; a broken transfer goes on where it stopped; only the SHA-256 sum decides whether it is right"""
    K = outside(a); name in K or die(f'{name} is not in packs.tsv'); z, want, rel, zen = K[name]; q = os.path.join(to, name); os.makedirs(to, exist_ok=True)
    if os.path.exists(q) and os.path.getsize(q) == z and (seen.get(q) == os.stat(q).st_mtime_ns or sha(q) == want): seen[q] = os.stat(q).st_mtime_ns; return q      # an archive that serves many folders is read for its sum once in a call
    part = q + '.part'; why = ''
    for src in [a.source_of.rstrip('/') + '/' + name] if a.source_of else ([PLACE + rel + '/' + name] if rel != '-' else []) + ([zen] if zen != '-' else []):
        for turn in range(5):
            try:
                n = os.path.getsize(part) if os.path.exists(part) else 0
                if n > z: os.remove(part); n = 0
                if not src.startswith('http'):
                    with open(src, 'rb') as f, open(part, 'wb') as g: shutil.copyfileobj(f, g, 1 << 22)
                elif n < z:
                    print(f'  {name}, {(z - n) / 1e6:,.0f} MB from {src.split("/")[2]}', flush=True)
                    with urllib.request.urlopen(urllib.request.Request(src, headers={'Range': f'bytes={n}-'} if n else {}), timeout=120) as f, open(part, 'ab' if n and f.status == 206 else 'wb') as g: shutil.copyfileobj(f, g, 1 << 22)
                if os.path.getsize(part) == z:
                    if sha(part) == want: os.replace(part, q); seen[q] = os.stat(q).st_mtime_ns; return q
                    os.remove(part); why = 'another SHA-256 sum'
                elif os.path.getsize(part) > z: os.remove(part); why = 'another size'
            except (OSError, urllib.error.URLError, http.client.HTTPException) as e: why = str(e)[:200]; time.sleep(min(30, 2 ** turn))
            if why and '404' in why or not src.startswith('http'): break
    die(f'{name} could not be brought: {why}. You can also lay the file into {to} yourself')
def lacking(a, d, packs=False):
    """the files of the folder d that lie outside of the repository (DATA.tsv: file, bytes, SHA-256, the archive or file of packs.tsv that holds it) and are not here yet"""
    p = os.path.join(a.root, d, 'DATA.tsv'); K = outside(a); here = lambda r: os.path.exists(os.path.join(a.root, d, r[0])) and os.path.getsize(os.path.join(a.root, d, r[0])) == int(r[1])
    return [r for r in tsv(p) if len(r) > 3 and r[3] in K and (packs or not r[3].endswith('.tar.zst')) and not here(r)] if os.path.exists(p) else []
def homeless(a, d):
    """the files of DATA.tsv of the folder d that are not here and whose archive has no line in packs.tsv, so that nothing can bring them (packs of texts are found by the index; a fourth field with a blank in it is a remark)"""
    p = os.path.join(a.root, d, 'DATA.tsv'); K = outside(a)
    return [r for r in tsv(p) if len(r) > 3 and r[3] not in K and ' ' not in r[3] and not r[3].endswith('.tar.zst') and not os.path.exists(os.path.join(a.root, d, r[0]))] if os.path.exists(p) else []
def tables(a, d, packs=False, bad=None):
    """brings the tables of the folder d and holds each one against its sum; with a list `bad` it goes on when an archive does not come, and puts the message there"""
    by = collections.defaultdict(list); [by[r[3]].append(r) for r in lacking(a, d, packs)]
    for x, L in sorted(by.items()):
        try: q = get(a, x, os.path.join(a.root, 'tables'))
        except SystemExit as e:
            if bad is None: raise
            bad.append(f'{str(e)[9:]} ({len(L)} tables of {d})'); print('  NOT BROUGHT: ' + bad[-1], flush=True); continue
        if re.fullmatch(r'tables\.\d+\.tar', x):
            with tarfile.open(q) as T:
                for r in L:
                    o = os.path.join(a.root, d, r[0]); os.makedirs(os.path.dirname(o), exist_ok=True)
                    with T.extractfile(d + '/' + r[0]) as f, open(o + '.part', 'wb') as g: shutil.copyfileobj(f, g, 1 << 22)
        else: r = L[0]; o = os.path.join(a.root, d, r[0]); os.makedirs(os.path.dirname(o), exist_ok=True); os.replace(q, o + '.part')
        for r in L:
            o = os.path.join(a.root, d, r[0])
            if sha(o + '.part') != r[2]: os.remove(o + '.part'); die(f'{d}/{r[0]}: another SHA-256 sum than DATA.tsv says')
            os.replace(o + '.part', o)
        print(f'  {d}: {len(L)} tables out of {x}', flush=True)
def fetch(a):
    bad = []; K = outside(a); lock = threading.Lock()
    def together(L):                                             # files of packs.tsv with their folders, four at a time; one that does not come does not stop the others
        done = [0]
        def one(x):
            n, to = x
            try: get(a, n, to); word = f'  {n}, {K[n][0] / 1e9:.2f} GB, is there'
            except SystemExit as e: word = '  NOT BROUGHT: ' + str(e)[9:]; bad.append(str(e)[9:])
            with lock: done[0] += 1; print(f'{word} ({done[0]} of {len(L)})', flush=True)
        with concurrent.futures.ThreadPoolExecutor(4) as ex: list(ex.map(one, L))
    for w in [a.out] + a.names:
        if w == 'lists':
            own = {n: os.path.join(a.root, n.split('.')[0]) for n in ('library.index.tsv.zst', 'texts.index.tsv.zst')}
            together([(n, own.get(n, a.lists)) for n in sorted(K) if n in own or re.fullmatch(r'(files|imports|compare)\.\d\d\.tsv\.zst', n)])
            bad += [f'{n}, one of the lists, has no line in packs.tsv' for n in (*own, 'files.01.tsv.zst', 'imports.01.tsv.zst', 'compare.01.tsv.zst') if n not in K and not os.path.exists(os.path.join(own.get(n, a.lists), n))]
        elif os.path.exists(os.path.join(w, 'PLAN.tsv')):
            together([(r[1], os.path.join(a.root, r[0])) for r in tsv(os.path.join(w, 'PACKS.tsv'))])
            for d in sorted({r[5] for r in tsv(os.path.join(w, 'PLAN.tsv')) if r[4] in ('program', 'search', 'box', 'assembled')}):
                tables(a, d, bad=bad); z = homeless(a, d)
                if z: bad.append(f'{len(z):,} tables of {d}, for instance {z[0][0]}: packs.tsv has no line for the archive {z[0][3]} that holds them')
        elif os.path.isdir(os.path.join(a.root, w)): tables(a, w.rstrip('/'), True, bad)      # asked for by its name: all files of its DATA.tsv, packs of texts too
        else: print(get(a, w, '.'))
    if bad: die(f'{len(bad):,} things did not come, all others are there:\n  ' + '\n  '.join(bad[:200]))
    print('everything is there')
def rows(a, p=None):
    p = p or a.out + '/PLAN.tsv'
    if not os.path.exists(p): die('no plan in ' + a.out)
    return [dict(zip(('lev', 'name', 'sum', 'imp', 'way', 'folder', 'opt', 'use'), r)) for r in tsv(p)]

def compare(a):
    """name -> text (SHA-256 of the Lean text), made (first 16 digits of the file as Lean wrote it for us), address (where the kept file is loaded), content, statements (first 16 digits); - = not known"""
    p = a.out + '/COMPARE.tsv'; return {r[0]: r[1:] for r in tsv(p)} if os.path.exists(p) else {}
def tree(pid):
    """the process pid with all below it, and the processor time that they have used so far (Linux; elsewhere nothing is known)"""
    up = collections.defaultdict(list); use = {}
    for p in filter(str.isdigit, os.listdir('/proc') if os.path.isdir('/proc') else ()):
        try:
            with open(f'/proc/{p}/stat') as f: l = f.read()
            f = l[l.rindex(')') + 2:].split(); up[int(f[1])].append(int(p)); use[int(p)] = sum(map(int, f[11:15]))
        except (OSError, ValueError, IndexError): pass
    z, q = [], [pid]
    while q: p = q.pop(); z.append(p); q += up[p]
    return z, sum(use.get(p, 0) for p in z) / os.sysconf('SC_CLK_TCK') if pid in use else None
def few(k, env=None):
    """the environment for one of k calls of make.sh that run side by side. Many programs start a process for every processor of the machine when nothing is set; k times that many may need more memory than there is, and a pool that has lost a process waits for ever. What the reader has set stays as it is"""
    return {**dict.fromkeys(('LANES', 'WORKERS', 'THREADS', 'PROCS'), str(max(1, min(16, (os.cpu_count() or 1) // max(1, k))))), **(env or os.environ)}
def run(a, cmd, cwd, env=None):
    """runs a program of a folder. One that uses less than a hundredth of one processor over --idle minutes stands still (one of its processes stopped, the others wait for it) and is ended"""
    out = tempfile.TemporaryFile(); x = subprocess.Popen(cmd, cwd=cwd, env=env, stdout=out, stderr=subprocess.PIPE, text=True, errors='replace'); used = None; since = time.time(); still = ''
    def said():                                                  # some programs say on the normal output why they stop
        out.seek(max(0, out.seek(0, 2) - 2000)); return out.read().decode('utf-8', 'replace')
    while True:
        try: _, e = x.communicate(timeout=max(1, min(60, a.idle * 20))); return argparse.Namespace(returncode=x.returncode or (1 if still else 0), stderr=(e if (e or '').strip() else said()) + still)
        except subprocess.TimeoutExpired:
            t = time.time()
            if used is not None and t - since < a.idle * 60: continue
            z, now = tree(x.pid)
            if used is None or now is None or not 0 <= now - used < 0.01 * (t - since): used = now; since = t; continue
            still = f' It stood still for {a.idle:g} minutes and was ended.'
            for p in z[::-1]:
                try: os.kill(p, 9)
                except OSError: pass
def helper(x): return x[0] in '._' or x.endswith('.so')
def aside(a, src, d, back=False):
    """what the program of the folder d lays into src for itself (names that begin with . or _, and *.so: compiled helpers, unpacked tables) goes to OUT/helpers/<d> behind its calls and comes back before its next ones; other folders lay other things there under the same names"""
    h = os.path.join(os.path.abspath(a.out), 'helpers', d.replace('/', '_')); p, q = (h, src) if back else (src, h)
    for x in sorted(filter(helper, os.listdir(p))) if os.path.isdir(p) else ():
        os.makedirs(q, exist_ok=True); y = os.path.join(q, x)
        if os.path.isdir(y) and not os.path.islink(y): shutil.rmtree(y)
        os.replace(os.path.join(p, x), y)
def boxes(a):
    """the way `box`: the program of the folder makes all files of a box anew. The file on top keeps its name and its theorem; the files inside can be others than ours, more or fewer. One call of make.sh for each box file
    that something outside of the boxes imports, or that was asked for; then the new files stand in PLAN.tsv in place of ours (PLAN_OURS.tsv is the plan with our files). A second call asks only for what is not there yet"""
    ours = a.out + '/PLAN_OURS.tsv'; R = rows(a, ours if os.path.exists(ours) else None); B = {r['name']: r for r in R if r['way'] == 'box'}
    if not B: return
    src = os.path.abspath(a.out + '/src'); os.makedirs(src, exist_ok=True); there = lambda n: os.path.exists(src + '/' + path(n, '.lean')); t = time.time(); why = {}; first = {}
    want = {x for r in R if r['way'] != 'box' for x in r['imp'].split(',')} | {l.strip() for l in open(a.out + '/WANTED.txt', encoding='utf-8')}; top = [n for n in B if n in want]; side = {n for n in B if n not in want and B[n].get('use')}; row = [0]      # side = box files that a program only reads: written, their rows stay
    lack = {d: len(lacking(a, d)) for d in {B[n]['folder'] for n in [*top, *side]}}
    for d in lack: aside(a, src, d, True)
    def call(n):
        d = B[n]['folder']
        if there(n) or row[0] >= 20: return                      # twenty failures one after the other: nothing comes out now
        if lack[d]: why[n] = f'{lack[d]} of the tables of {d} are not here: python3 rebuild.py fetch {d}'; return
        x = run(a, ['bash', 'make.sh', n, src], os.path.join(a.root, d), few(min(a.jobs, len(top) + len(side))))
        row[0] = 0 if there(n) else row[0] + 1
        if not there(n): why[n] = last_words(x.stderr) or f'code {x.returncode}'
    for n in [*top, *sorted(side)]: first.setdefault(B[n]['folder'], n)
    if first:
        with concurrent.futures.ThreadPoolExecutor(len(first)) as ex: list(ex.map(call, first.values()))      # the first call of a folder alone: it may compile its programs
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex: list(ex.map(call, random.Random(1).sample([*top, *sorted(side)], len(top) + len(side))))      # in mixed order: neighbours often come out of one call
    for d in lack: aside(a, src, d)
    def imports(n):
        with open(src + '/' + path(n, '.lean'), encoding='utf-8') as f: return [x for x in re.findall(r'^(?:public\s+)?import\s+(?:all\s+)?(\S+)', f.read(1 << 20), re.M) if x.split('.')[0] not in ('Init', 'Std', 'Lean', 'Lake', 'Mathlib', 'Batteries', 'Aesop', 'Qq', 'Plausible', 'ProofWidgets', 'LeanSearchClient', 'ImportGraph', 'Cli')]
    have = {r['name'] for r in R if r['way'] != 'box'}; made, lost, old = {}, collections.Counter(), set()
    def walk(n):                                                 # the files of one box, each behind the files that it imports
        q, z = [(n, False)], []
        while q:
            x, done = q.pop()
            if done: z.append(made[x]); continue
            if x in made: continue
            i = imports(x); r = B[n]; made[x] = [r['lev'], x, B[x]['sum'] if x in B and x == n else '-', ','.join(y for y in i if y in have or there(y)), 'box', r['folder'], r['opt']]; q.append((x, True))
            for y in i:
                if y in have or y in made: continue
                if there(y): q.append((y, False))
                else: lost[y] += 1
        return z
    q = [n for n in top if not there(n)]
    while q:                                                     # a box that did not come: its rows stay as they are
        x = q.pop()
        if x in B and x not in old: old.add(x); q += B[x]['imp'].split(',')
    out = []; more = []
    for r in R:
        n = r['name']
        if r['way'] != 'box' or n in old or n in side: out.append([v for v in r.values()])
        elif n in top: out += walk(n)
    if lost:                                                     # library modules that our files of these boxes did not need: a plan for them alone, its rows go in front
        m = a.out + '/more'; open(a.out + '/MORE.txt', 'w', encoding='utf-8').writelines(x + '\n' for x in sorted(lost)); shutil.rmtree(m, ignore_errors=True)
        x = subprocess.run([sys.executable, os.path.abspath(__file__), 'plan', m, '@' + a.out + '/MORE.txt', '--lists', a.lists, '--root', a.root] + (['--map', a.map] if a.map else []) + (['--source', a.source] if a.source else []), capture_output=True, text=True)
        if x.returncode: print(f'the new files import {len(lost):,} modules that the plan does not have, for instance {list(lost)[:3]}, and no plan for them came: {(x.stderr or x.stdout).strip()[-300:]}\n(the lists of the whole proof are looked for in {a.lists}, --lists names another folder)')
        else:
            more = [r for r in tsv(m + '/PLAN.tsv') if r[1] not in have and r[4] != 'box']; add = {r[1] for r in more}
            for k in ('COMPARE.tsv', 'PACKS.tsv'):
                if os.path.exists(m + '/' + k): open(a.out + '/' + k, 'a', encoding='utf-8').writelines(l for l in open(m + '/' + k, encoding='utf-8') if l[0] != '#' and (k == 'PACKS.tsv' or l.split('\t')[0] in add))
            for r in out:                                        # the new files wait for them too
                if r[1] in made: r[3] = ','.join(y for y in imports(r[1]) if y in have or y in add or there(y))
            print(f'{len(more):>10,} files more in the plan, which the new files import; if they do not come now: python3 rebuild.py fetch {a.out}, then this step once more')
    if not os.path.exists(ours): os.replace(a.out + '/PLAN.tsv', ours)
    if more: z = open(ours, encoding='utf-8').read(); open(ours, 'w', encoding='utf-8').write(''.join('\t'.join(r) + '\n' for r in more) + z)
    with open(a.out + '/PLAN.tsv.part', 'w', encoding='utf-8') as f: f.writelines('\t'.join(x) + '\n' for x in more + out)
    os.replace(a.out + '/PLAN.tsv.part', a.out + '/PLAN.tsv')
    print(f'{sum(map(there, top)):>10,} of {len(top):,} boxes made anew, in {len(made):,} files in place of our {len(B) - len(old) - len(side):,}, {time.time() - t:.0f} s' + (f'; {sum(map(there, side)):,} of {len(side):,} box files that are only read' if side else ''), flush=True)
    for n, w in list(why.items())[:5]: print(f'           {n} did not come: {w}')
def our_digits(a):
    """Our texts were made with a C library built for x86-64-v3 processors. Built for all x86-64 processors, as in most systems, the same library gives hypot, and the length and the square root of a complex number, another
    last digit in one of ten numbers, and in a rare text that digit decides. files/same_digits.c has these three functions as they were; a text that came out with another sum is asked for once more with them in front."""
    so = os.path.abspath(a.out + '/same_digits.so'); src = next((p for p in (os.path.join(a.root, '..', 'files', 'same_digits.c'), os.path.join(a.root, 'files', 'same_digits.c'), os.path.join(HERE, '..', 'files', 'same_digits.c')) if os.path.exists(p)), '')
    for cc in ('cc', 'gcc', 'clang'):
        if src and shutil.which(cc) and subprocess.run([cc, '-O2', '-march=x86-64', '-mtune=generic', '-ffp-contract=off', '-fPIC', '-shared', '-o', so, src, '-lm'], stderr=subprocess.DEVNULL).returncode == 0: return dict(os.environ, LD_PRELOAD=so)
def many(a, d, known={}):
    """how the folder d writes many texts in one call: its make_many.sh, else its line in MANY.tsv (folder TAB command), else nothing. The command runs in the folder and finds NAMES (a file with one name a line), OUT and JOBS in its environment"""
    if not known: p = os.path.join(a.root, 'MANY.tsv'); known[''] = ''; known.update((r[0], r[1]) for r in (tsv(p) if os.path.exists(p) else ()) if len(r) > 1)
    return 'bash make_many.sh "$NAMES" "$OUT" "$JOBS"' if os.path.exists(os.path.join(a.root, d, 'make_many.sh')) else known.get(d, '')
def side_by_side(a, W, src, why, three):
    """program folders that read nothing from outside, all at the same time, --jobs calls together; the first call of each folder alone (many lay down a kit or compile their programs then); twenty failures one after the other end a folder"""
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex, concurrent.futures.ThreadPoolExecutor(len(W)) as each:      # ex makes the calls, a thread of each only waits for its folder
        def folder(x):
            (way, d), N = x; t = time.time(); base = os.path.join(a.root, d); row = [0]; lock = threading.Lock()
            mine = os.path.join(os.path.abspath(a.out), 'own', d.replace('/', '_')); os.makedirs(mine, exist_ok=True); there = lambda n: os.path.exists(src + '/' + path(n, '.lean')) or os.path.exists(mine + '/' + path(n, '.lean'))      # an output folder of its own: folders lay helpers there under the same names
            def call(n, cmd, env=None):
                if row[0] >= 20 or n and (there(n) or n in three): return
                try: x = run(a, cmd, base, env); c, e = x.returncode, last_words(x.stderr)
                except OSError as z: c, e = 1, str(z)
                with lock:
                    if c == 3 and n and not there(n): three.add(n)
                    row[0] = row[0] + (0.01 if n in three else 1) if c and not (n and there(n)) else 0
                    if c: why[d] = (n + ': ' if n else '') + e
            one = lambda n: call(n, ['bash', 'make.sh', n, mine], few(a.jobs))
            if lacking(a, d): why[d] = f'{len(lacking(a, d))} of its tables are not here: python3 rebuild.py fetch {d}'
            elif os.path.exists(os.path.join(base, 'make_many.sh')):
                p = os.path.abspath(a.out + '/names.' + d.replace('/', '_') + '.txt'); open(p, 'w', encoding='utf-8').write('\n'.join(N) + '\n')
                ex.submit(call, '', ['bash', 'make_many.sh', p, mine, '1'], dict(os.environ, JOBS='1', LANES='1')).result()
            else:
                M = random.Random(1).sample(N, len(N)); ex.submit(one, M[0]).result()      # neighbours in the list often come out of one call: in any other order the calls that run side by side work at different things
                for i in range(1, len(M), 1000): list(ex.map(one, M[i:i + 1000]))
            for r, D, z in os.walk(mine):                        # what is no helper goes into src
                if r == mine: D[:] = [x for x in D if not helper(x)]; z = [x for x in z if not helper(x)]
                q = os.path.join(src, os.path.relpath(r, mine)); z and os.makedirs(q, exist_ok=True); [os.replace(os.path.join(r, x), os.path.join(q, x)) for x in z if not os.path.exists(os.path.join(q, x))]
            print(f'{sum(map(there, N)):>10,} of {len(N):,} texts by {way} {d}, {time.time() - t:.0f} s', flush=True)
        list(each.map(folder, W))
def texts(a):
    boxes(a)
    R = [r for r in rows(a) if r['way'] != 'assembled']; src = os.path.abspath(a.out + '/src'); os.makedirs(src, exist_ok=True); todo = collections.defaultdict(list); there = lambda n: os.path.exists(src + '/' + path(n, '.lean'))
    for r in R:
        if not there(r['name']) and r['way'] in ('library', 'texts', 'program', 'search'): todo[r['way'], r['folder']].append(r['name'])
    low = {}; rank = {'library': 0, 'texts': 1, 'program': 2, 'search': 2}; before = None; why = {}; three = set(); taken = {r['name'] for r in R if r['way'] in ('library', 'texts')}      # taken = out of the packs already; three = the files that their program can not make on this processor (code 3, nothing written)
    for r in R: k = r['way'], r['folder']; low[k] = min(low.get(k, 1 << 60), int(r['lev']))
    work = sorted(todo.items(), key=lambda x: (rank[x[0][0]], low[x[0]], x[0][1]))
    if any(map(helper, os.listdir(src))): aside(a, src, next(f'former.{k}' for k in itertools.count() if not os.path.exists(f'{a.out}/helpers/former.{k}')))      # left there by a call that was broken off, or by an older edition: nobody knows whose
    while work:                                              # a program may read texts that another folder writes: texts first, then the programs in the order of the plan, and what stopped once more as long as something new came
      free = [x for x in work if x[0][0] in ('program', 'search') and alone_ok(a, x[0][1]) and (len(x[1]) <= 20 or not many(a, x[0][1]))]; free = free if len(free) > 1 and before is None else []
      first = [x for x in work if x[0][0] in ('library', 'texts')]
      for (way, d), N in first + [(('', ''), free)] * bool(free) + [x for x in work if x not in first and x not in free]:
        if not way: side_by_side(a, N, src, why, three); continue
        t = time.time(); base = os.path.join(a.root, d)
        if way in ('library', 'texts'):
            for n in N:                                          # texts that lie there as files: library/A/B.lean, texts/A/B.lean
                p = os.path.join(a.root, way, path(n, '.lean'))
                if os.path.exists(p): q = src + '/' + path(n, '.lean'); os.makedirs(os.path.dirname(q), exist_ok=True); open(q, 'wb').write(open(p, 'rb').read())
            left = {n for n in N if not there(n)}; packs = collections.defaultdict(list); index = os.path.join(a.root, way, way + '.index.tsv.zst')
            if left and os.path.exists(index):                   # packs: the index says in which one a text lies
                f = zcat(index)
                for l in f:
                    n, _, p = l.rstrip('\n').partition('\t')
                    if n in left: packs[p].append(n)
            for x in sorted({x for p in packs for x in p.split(',')[1:]}):      # data files that Lean reads while it compiles these texts: a pack of its own, unpacked whole beside them
                y = os.path.join(a.root, way, x); k = sum(len(z) for p, z in packs.items() if x in p.split(',')[1:])
                if not os.path.exists(y): print(f'{k:>10,} texts need the pack {x} too, which is not in {os.path.join(a.root, way)}')
                elif not os.path.exists(a.out + '/' + x + '.done'): subprocess.run(['bash', '-c', f"zstd -dcq --long=31 < '{y}' | tar -xf - -C '{src}'"], check=True); open(a.out + '/' + x + '.done', 'w').close()
            def unpack(k):
                i, (p, z) = k; p = p.split(',')[0]; q = os.path.join(a.root, way, p); take = f'{a.out}/take.{i}.txt'
                if not os.path.exists(q): print(f'{len(z):>10,} texts lie in the pack {p}, which is not in {os.path.join(a.root, way)}'); return
                with open(take, 'w', encoding='utf-8') as f: f.write('\n'.join(path(n, '.lean') for n in z) + '\n')
                subprocess.run(['bash', '-c', f"zstd -dcq --long=31 < '{q}' | tar -xf - -C '{src}' -T '{take}'"]); os.remove(take)
            with concurrent.futures.ThreadPoolExecutor(min(16, a.jobs)) as ex: list(ex.map(unpack, enumerate(sorted(packs.items()))))
        elif lacking(a, d): why[d] = f'{len(lacking(a, d))} of its tables are not here: python3 rebuild.py fetch {d}'
        else:
            own = os.path.exists(os.path.join(base, 'make_many.sh')); all_ = N; aside(a, src, d, True)
            if many(a, d) and (own or len(N) > 1):
                p = os.path.abspath(a.out + '/names.txt'); open(p, 'w', encoding='utf-8').write('\n'.join(N) + '\n')
                x = run(a, ['bash', '-c', many(a, d)], base, dict(os.environ, NAMES=p, OUT=src, JOBS=str(a.jobs), LANES=str(a.jobs))); why[d] = last_words(x.stderr) if x.returncode else ''
            N = [] if own else [n for n in N if not there(n)]
            if N:
                N = random.Random(1).sample(N, len(N))       # neighbours in the list often come out of one call: in any other order the calls that run side by side work at different things
                row = [0]; lock = threading.Lock()           # --jobs calls at a time; twenty failures one after the other: nothing comes out of this folder now (code 3 = not on this processor: that says little about the next file, so two thousand of these)
                def call(n):
                    if there(n) or n in three or row[0] >= 20: return
                    x = run(a, ['bash', 'make.sh', n, src], base, few(min(a.jobs, len(N))))
                    with lock:
                        if x.returncode == 3 and not there(n): three.add(n)
                        row[0] = row[0] + (0.01 if n in three else 1) if x.returncode and not there(n) else 0
                        if x.returncode: why[d] = n + ': ' + last_words(x.stderr)
                call(N[0])                                   # the first call alone: many folders lay down a kit or compile their programs then
                with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex:
                    for i in range(0, len(N), 10000): list(ex.map(call, N[i:i + 10000]))
            N = all_; aside(a, src, d)
        print(f'{sum(map(there, N)):>10,} of {len(N):,} texts by {way} {d}, {time.time() - t:.0f} s', flush=True)
      ahead = {k for k, _ in free} if any(there(n) for k, N in work if k[0] in ('program', 'search') and (k, N) not in free for n in N) else ()      # a folder that ran ahead of the others and lacks texts is called once more behind them: it may read what they have written now, whatever its INPUTS.tsv says
      work = [(k, z) for k, z in ((k, [n for n in N if not there(n)]) for k, N in work if k[0] in ('program', 'search') and (k in ahead or not alone_ok(a, k[1]))) if z]; left = sum(len(z) for _, z in work)
      if left == before:
          for (way, d), z in work: print(f'{len(z):>10,} texts NOT written by {way} {d}: {why.get(d) or "no message"}' + (f' ({len(homeless(a, d)):,} of its tables are not here, and packs.tsv has no line for their archives)' if homeless(a, d) else ''))
          break
      before = left
    c = compare(a); known = lambda n: c.get(n, ['-'])[0]; file = lambda n: src + '/' + path(n, '.lean'); no = {}; count = collections.Counter()
    state = lambda n: 'missing' if not there(n) else 'unknown' if known(n) == '-' else 'right' if sha(file(n)) == known(n) else 'other'      # unknown = we have published no sum of this text
    again = collections.defaultdict(list)                    # calls side by side can disturb each other (one work folder for a group of files): what is missing or has another sum is asked for once more, one call at a time
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex:
        for i in range(0, len(R), 10000):
            for r, x in zip(R[i:i + 10000], ex.map(lambda r: state(r['name']), R[i:i + 10000])):
                count[x] += 1
                if x in ('missing', 'other'):
                    no[r['name']] = x
                    if r['way'] in ('program', 'search') and r['name'] not in three: again[r['folder']].append(r['name'])
    def rounds():                                            # first as it is; then, only for what still has another sum, with our last digits in front
        yield from ((d, N, None) for d, N in sorted(again.items()))
        front = our_digits(a) if 'other' in no.values() else None
        if front: yield from ((d, z, front) for d, z in ((d, [n for n in N if no.get(n) == 'other']) for d, N in sorted(again.items())) if z)
    for d, N, front in rounds():
        base = os.path.join(a.root, d); t = time.time(); last = [t]; right = [0]; row = [0]; asked = [0]; lock = threading.Lock()
        if lacking(a, d) or not os.path.exists(os.path.join(base, 'make.sh')): continue
        alone = alone_ok(a, d); lanes = queue.Queue(); [lanes.put(os.path.abspath(f'{a.out}/lanes/{i}')) for i in range(a.jobs if alone else 1)]      # a folder that reads nothing from outside: side by side, each lane with an output folder of its own
        if not alone: aside(a, src, d, True)
        def once_more(n):
            if row[0] >= 20 or time.time() - last[0] > 600: return
            to = lanes.get(); p = file(n); q = (to + '/' + path(n, '.lean')) if alone else p; first = p + '.first'; f = ''
            try:
                if alone: os.makedirs(to, exist_ok=True); os.path.exists(q) and os.remove(q)
                elif os.path.exists(p): os.replace(p, first)
                x = run(a, ['bash', 'make.sh', n, to if alone else src], base, few(min(a.jobs, len(N)) if alone else 1, front))
                if x.returncode: f = n + ': ' + last_words(x.stderr)
                if alone and os.path.exists(q): os.makedirs(os.path.dirname(p), exist_ok=True); shutil.move(q, p + '.new'); os.replace(p + '.new', p)
                elif not there(n) and os.path.exists(first): os.replace(first, p)
                elif not alone and os.path.exists(first): os.remove(first)
            finally: lanes.put(to)
            z = state(n)
            with lock:
                asked[0] += 1; count[no.pop(n)] -= 1; count[z] += 1
                if f: why[d] = f
                if z in ('right', 'unknown'): right[0] += 1; row[0] = 0; last[0] = time.time()
                else: row[0] += 0.01 if x.returncode == 3 and z == 'missing' else 1; no[n] = z
        with concurrent.futures.ThreadPoolExecutor(a.jobs if alone else 1) as ex:
            for i in range(0, len(N), 10000): list(ex.map(once_more, N[i:i + 10000]))
        if alone: shutil.rmtree(a.out + '/lanes', ignore_errors=True)
        else: aside(a, src, d)
        print(f'{right[0]:>10,} of {asked[0]:,} texts right by {"a call with files/same_digits.c in front" if front else "a second call"}, {"side by side in folders of their own" if alone else "one at a time"}, {d}, {time.time() - t:.0f} s' + (f' ({len(N):,} were missing or had another sum)' if len(N) > asked[0] else '') + (f'; {why[d]}' if asked[0] > right[0] and why.get(d) else ''), flush=True)
    if c:
        diff = [n for n, x in no.items() if x == 'other']; open(a.out + '/TEXTS_WITH_ANOTHER_SUM.txt', 'w').write(''.join(n + '\n' for n in diff))
        print(f'texts with the published sum {count["right"]:,}, with another one {len(diff):,}' + (f', for instance {diff[:3]}' if diff else '') + (f', without a published sum {count["unknown"]:,}' if count['unknown'] else ''))
    if three: print(f'{len(three):>10,} texts can not be made here, as their programs say (code 3: AVX-512, AVX2, a compiler or a package that they need is missing, or other last digits come out), for instance {sorted(three)[:2]}')
    help_ = [n for n in no if n not in taken]; k = in_packs(a, help_)
    if k: print(f'{k:>10,} of the texts that are missing or have another sum lie in the packs too: `python3 rebuild.py plan {a.out} --packs`, then `fetch {a.out}` and `texts {a.out}` take them from there')
    no = [n for n, x in no.items() if x == 'missing']; print(f'texts there {len(R) - len(no):,} of {len(R):,}' + (f'; missing for instance {no[:3]}' if no else ''))

def code(s):
    """a Lean text without its comments (-- to the end of the line, /- .. -/ in one another); strings stay, they can be read as code"""
    z, i, deep = [], 0, 0
    while i < len(s):
        m = re.compile(r'/-|-/' if deep else r'/-|--|"').search(s, i)
        if deep:
            if not m: break
            deep += 1 if m.group() == '/-' else -1; i = m.end(); continue
        if not m: z.append(s[i:]); break
        z.append(s[i:m.start()]); i = m.end()
        if m.group() == '/-': deep = 1; z.append(' ')
        elif m.group() == '--': i = s.find('\n', i); i = len(s) if i < 0 else i
        elif s[m.start() - 1:i + 1] == "'\"'": z.append('"')
        else: n = re.compile(r'"(?:[^"\\]|\\.)*"', re.S).match(s, m.start()); i = n.end() if n else len(s); z.append(s[m.start():i])
    return ''.join(z)
OWN = r'''import Lean
open Lean
/-- what a compiled file declares or names that no file of the proof does: an axiom of its own, `sorry`, a calculation that only compiled code has done; one line for each, then END.
  The words after the file are theorems that a search left open while Lean compiled it (PART .. OPEN): a line `- no theorem NAME` for each one that the file does not declare -/
def main (args : List String) : IO Unit := do
  let some f := args.head? | throw (IO.userError "no file")
  let parts : Array System.FilePath := #[f, f ++ ".server", f ++ ".private"]      -- a file with the line `module` keeps its proofs in a part of its own
  let there ← parts.allM (fun p => p.pathExists)
  let all ← if there then readModuleDataParts parts else (fun x => #[x]) <$> readModuleData f
  let some (d, _) := all.back? | throw (IO.userError "no data")
  let mut seen : NameSet := {}
  for c in d.constants do
    if let .axiomInfo v := c then IO.println s!"it declares the axiom {v.name}"
    let used := c.getUsedConstantsAsSet
    for x in [`sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler] do
      if !seen.contains x && used.contains x then seen := seen.insert x; IO.println s!"{c.name} uses {x}"
  for x in args.drop 1 do
    unless d.constants.any (·.name.toString == x) do IO.println s!"- no theorem {x}"
  IO.println "END"
'''
NONE = '- no theorem '; PART_OPEN = re.compile(r'(?m)(?:^|\binfo: )PART (\S+) OPEN[ \t\r]*$')      # what a command with chart_box in its name writes when its search leaves a part open
def build(a):
    R = [r for r in rows(a) if r.get('use') != 'text only']; src, lib, alt = (os.path.abspath(a.out + '/' + x) for x in ('src', 'lib', 'alt')); os.makedirs(lib, exist_ok=True)
    if a.lean and a.lean_path: lean, lp = a.lean, a.lean_path
    else:
        e = subprocess.run(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=a.lake, capture_output=True, text=True); lp = e.stdout.strip() or die('lake env in ' + a.lake + ': ' + e.stderr.strip()[:300])
        lean = subprocess.run(['lake', 'env', 'printenv', 'LEAN'], cwd=a.lake, capture_output=True, text=True).stdout.strip() or shutil.which('lean', path=subprocess.run(['lake', 'env', 'printenv', 'PATH'], cwd=a.lake, capture_output=True, text=True).stdout.strip() or None) or die('lake env in ' + a.lake + ' names no Lean (neither LEAN nor a lean on its PATH): give --lean and --lean-path')      # lake env sets LEAN itself; the command which is not on every system
    print(subprocess.run([lean, '--version'], capture_output=True, text=True).stdout.strip()); cmp_ = compare(a); store = None; src_ = os.path.join(a.root, 'checks', 'stored-form', 'program', 'store.cpp')
    if cmp_ and os.path.exists(src_): store = os.path.abspath(a.out + '/store'); os.path.exists(store) or subprocess.run(['g++', '-O2', '-std=c++17', '-pthread', '-w', '-o', store, src_], check=True)
    content = os.path.join(a.root, 'checks', 'content-sums', 'content.sh'); content = content if cmp_ and os.path.exists(content) else None
    def word(n, o, want):
        """the first of the steps that holds"""
        s = sha(o); text, made, addr, con, sta = (cmp_.get(n) or ['-'] * 5) + ['-'] * (5 - len(cmp_.get(n) or ['-'] * 5))
        if s == want or (made != '-' and s.startswith(made)): return 'FILE'
        if store and addr != '-' and subprocess.run([store, '--sum', o, addr], capture_output=True, text=True).stdout.split()[:1] == [want]: return 'STORED'
        if content and con != '-':
            z = subprocess.run(['bash', content, o], capture_output=True, text=True, env=env).stdout.split()
            if len(z) == 2: return 'CONTENT' if z[0].startswith(con) else 'STATEMENTS' if z[1].startswith(sta) else 'ACCEPTED'
        return 'ACCEPTED'
    own = os.path.abspath(a.out + '/own_axioms.lean'); open(own, 'w', encoding='utf-8').write(OWN)
    def judge(n, o, want, opened=(), how=''):
        """the word for a file that Lean has taken, and what speaks against it. Lean ends well on `sorry` (with a warning that a text can switch off), on an axiom that the text declares and on a calculation that only compiled code has done; a file that is not ours to the last constant is asked for these"""
        w = word(n, o, want)
        if w not in ('STATEMENTS', 'ACCEPTED'): return w, ''
        x = subprocess.run([lean, '--run', own, o] + (list(opened) if w == 'ACCEPTED' else []), capture_output=True, text=True, env=env); z = [y for y in x.stdout.split('\n') if y]
        if x.returncode or z[-1:] != ['END']: return 'STOPPED', 'the look for `sorry` and for axioms did not come to its end: ' + ' '.join((x.stdout + x.stderr).split())[-200:]
        gone = [y[len(NONE):] for y in z if y.startswith(NONE)]; z = [y for y in z if not y.startswith(NONE)]      # parts left open that the file has no theorem for (a command can prove a part in another way after that line)
        text = open(src + '/' + path(n, '.lean'), encoding='utf-8', errors='replace').read(); text = code(text) + ' ' + by[n]['opt']      # the words in the code or in a string of the text, or in the options of the call
        z = z[:-1] + [f'its text or its options name {y}, {what}' for y, what in (('skipKernelTC', "the option that switches the kernel's check off"), ('WithoutChecking', 'which puts a constant past the kernel'), ('doCheck', 'with which a constant can be put past the kernel')) if y in text]
        return ('FAILED', 'Lean took the file, but ' + '; '.join(z[:3])) if z else ('NO THEOREM', f'a search that Lean started for it left {len(gone)} part{"s" * (len(gone) > 1)} open, and the file has no theorem of that name, for instance {gone[0]}{how}') if gone else (w, '')
    env = dict(os.environ, LEAN_PATH=lib + ':' + lp, LEAN=os.path.abspath(lean) if os.path.sep in lean else lean); by = {r['name']: r for r in R}; res = {}
    if os.path.exists(a.out + '/RESULT.tsv'): res = {n: w for n, w in {r[0]: r[1] for r in tsv(a.out + '/RESULT.tsv')}.items() if w in GOOD}      # the last word about a file counts
    twice = {n for n, w in ({r[0]: r[1] for r in tsv(a.out + '/RESULT.tsv')} if os.path.exists(a.out + '/RESULT.tsv') else {}).items() if w == 'NO THEOREM'}; hollow = {}; form, odd, lack = forms(a, lib, set(by))      # twice: without the form of the table this time; hollow: file -> a file below it without its theorem
    if odd: print(f'remark: {odd:,} lines of FORMS_BY_FILE or OPEN_IN_OURS are passed over (four fields: file, a variable K40CHART.., PACKAGE/NAME, the form; two: file, theorem)')
    again = []; k = -1
    while k != len(again):                                       # a file accepted above one that is made again now was held against its older form: it is asked again too. Once more until nothing is new: rows that `texts` puts in front of the plan stand before their imports
        k = len(again)
        for r in R:
            if r['name'] in res and any(x in by and x not in res for x in r['imp'].split(',') if x): del res[r['name']]; again.append(r['name'])
    up = collections.defaultdict(list); wait = {}; high = {}
    for r in R:
        i = [x for x in r['imp'].split(',') if x]
        if r['name'] in res: continue
        wait[r['name']] = sum(x not in res for x in i)
        for x in i: up[x].append(r['name'])
    for r in reversed(R): high[r['name']] = 1 + max((high.get(x, 0) for x in up[r['name']]), default=0)      # length of the longest chain of files above it: long chains first
    q = queue.PriorityQueue(); lock = threading.Lock(); left = [len(wait)]; log = open(a.out + '/RESULT.tsv', 'a', encoding='utf-8'); t0 = time.time(); last = [t0]
    log.writelines(f'{n}\tLEFT OUT\t0.0\t0.0\t0\ta file below it is made again\n' for n in again); log.flush()      # its old word ends here, also when this call does not come to its end
    def finish(n, w, wall=0.0, cpu=0.0, mem=0, why=''):
        with lock:
            stack = [(n, w, wall, cpu, mem, why)]
            while stack:
                n, w, wall, cpu, mem, why = stack.pop()
                if n in res: continue
                res[n] = w; left[0] -= 1; log.write(f'{n}\t{w}\t{wall:.1f}\t{cpu:.1f}\t{mem}\t{why}\n')
                for x in up[n]:
                    if x in res: continue
                    if w in ('FAILED', 'STOPPED', 'LEFT OUT'): stack.append((x, 'LEFT OUT', 0.0, 0.0, 0, 'a file below it is missing'))
                    else:
                        if w == 'NO THEOREM' or n in hollow: hollow.setdefault(x, n if w == 'NO THEOREM' else hollow[n])      # Lean is asked about it all the same: it may not need that theorem
                        wait[x] -= 1
                        if not wait[x]: q.put((-high[x], x))
            log.flush()
            if time.time() - last[0] > 60 or not left[0]: last[0] = time.time(); print(f'{time.time() - t0:7.0f} s  ' + ', '.join(f'{k:,} {w}' for w, k in sorted(collections.Counter(res.values()).items())) + f', to do {left[0]:,}', flush=True)
            if not left[0]:
                for _ in range(a.jobs): q.put((1, ''))
    for r in R:                                                  # an import that is neither in the plan nor accepted would be waited for without an end
        none = [x for x in r['imp'].split(',') if x and x not in by and x not in res]
        if none and r['name'] not in res: finish(r['name'], 'LEFT OUT', why=f'it imports {none[0]}, which is not in the plan')
    def one(n, first=None):
        r = by[n]; f = path(n, '.lean')
        if r['way'] == 'assembled':
            t = time.time(); x = subprocess.run(['bash', 'make.sh', n, lib, lib], cwd=os.path.join(a.root, r['folder']), env=env, capture_output=True, text=True); o = lib + '/' + path(n, '.olean')
            z = stopped(x.returncode, x.stdout + x.stderr) if x.returncode else ''
            return finish(n, word(n, o, r['sum']) if x.returncode == 0 and os.path.exists(o) else 'STOPPED' if z else 'FAILED', time.time() - t, why='' if x.returncode == 0 else z + ' '.join((x.stdout + x.stderr).split())[:300])
        if not os.path.exists(src + '/' + f): return finish(n, 'LEFT OUT', why='no text')
        o = lib + '/' + path(n, '.olean'); os.makedirs(os.path.dirname(o), exist_ok=True); opt = options(r['opt']); cwd, g = src, f
        for x in [x for x in opt if x.startswith('module=')]:      # our file was compiled under another module name: the names of private helpers carry it
            opt.remove(x); g = path(x[7:], '.lean'); cwd = alt; os.makedirs(os.path.dirname(cwd + '/' + g), exist_ok=True); open(cwd + '/' + g, 'wb').write(open(src + '/' + f, 'rb').read())
        err = o + '.txt'; late = []; mine = {k: v for k, v in ({} if n in twice or first else form.get(n, {})).items() if os.path.exists(v)}; e = dict(env, **mine)      # the form with which our file was made, as the variable that its command reads first
        def call(opt):
            late.clear()
            t = time.time()
            with open(err, 'wb') as h: x = subprocess.Popen([lean, *opt, '-o', o, '-i', o[:-5] + 'ilean', g], cwd=cwd, env=e, stdout=h, stderr=subprocess.STDOUT)
            clock = threading.Timer(a.minutes * 60, lambda: (late.append(n), x.kill())); clock.start(); _, st, u = os.wait4(x.pid, 0); clock.cancel(); x.returncode = os.waitstatus_to_exitcode(st)
            return x.returncode, time.time() - t, u.ru_utime + u.ru_stime, u.ru_maxrss // 1024, open(err, encoding='utf-8', errors='replace').read()
        code, t, cpu, mem, w = call(opt); wide = ''
        if (code or not os.path.exists(o)) and (code in (-6, -11) or re.search(r'recursion|[Ss]tack overflow|heartbeats|deterministic timeout', w)):      # Lean stopped at one of its limits, not at an error of the text: once more with large ones (some files were first compiled so; a limit leaves no trace in the compiled file)
            code, t1, cpu1, mem1, w = call([x for x in opt if not re.match(r'--tstack|-T|-DmaxRecDepth|-DmaxHeartbeats', x)] + ['--tstack=4194304', '-DmaxRecDepth=1000000', '-DmaxHeartbeats=0']); t += t1; cpu += cpu1; mem = max(mem, mem1); wide = 'with large limits'
        if first: t, cpu, mem = t + first[0], cpu + first[1], max(mem, first[2])      # the first call, with the form of the table, counts too
        m = re.search(r'no planner: .*?\bput (\S+) into a folder of LEAN_PATH', w) if code else None
        if m: return finish(n, 'LEFT OUT', t, cpu, mem, f'Lean starts the search program {m.group(1)} while it compiles this file, and it is not there' + ''.join(f': {d}/README.md' for d in guides(a)[:1]))
        h = re.search(r"[Uu]nknown (?:constant|identifier|declaration)[^\n]*?([\w.!?']+\.(?:match|_proof|_simp|_aux|_eq|eq|_unary|proof|_lambda)_\d+)", w) if code else None
        if h: return finish(n, 'FAILED', t, cpu, mem, f'it names {h.group(1)}, a helper that Lean itself has numbered in a file below; the numbers depend on Elab.async, so that file was compiled here with the other setting than ours (README.md, Options); code {code} ' + ' '.join(w.split())[:200])
        if code or not os.path.exists(o): z = stopped(code, w, f'{a.minutes} minutes' if late else ''); return finish(n, 'STOPPED' if z else 'LEFT OUT' if n in hollow else 'FAILED', t, cpu, mem, z + ('' if z or n not in hollow else f'{hollow[n]} below it has no theorem; ') + f'code {code} ' + ' '.join(w.split())[:300])
        how = (f'; first with {first[3]}, the form that FORMS_BY_FILE names, then with the starter under its own name' if first else '') + ': the next call of `build` asks it again (a starter that stops by the clock can close it with fewer --jobs; the README.md of its folder names the forms of its starter)'
        PART_OPEN.search(w) or os.remove(err); x, y = judge(n, o, r['sum'], [p for p in PART_OPEN.findall(w) if p not in lack.get(n, ())], how)      # Lean's words stay where a part was left open; a part that our own file lacks too is no fault
        if x == 'NO THEOREM' and mine: return one(n, (t, cpu, mem, ', '.join(sorted(os.path.basename(v) for v in mine.values()))))      # the form of the table left a part open (its clock, on a busy machine): once more, with the starter under its own name
        finish(n, x, t, cpu, mem, y or ', '.join(x for x in ('warning' if 'warning' in w else '', wide, f'with the starter under its own name; {first[3]}, the form that FORMS_BY_FILE names, had left a part open' if first else '') if x))
    def worker():
        while True:
            _, n = q.get()
            if not n: return
            try: one(n)
            except Exception as e: finish(n, 'STOPPED', why=repr(e)[:200])      # no word of Lean about the file
    for n, k in wait.items():
        if not k: q.put((-high[n], n))
    if left[0]:
        T = [threading.Thread(target=worker) for _ in range(a.jobs)]; [x.start() for x in T]; [x.join() for x in T]
    report(a)
def report(a):
    k = list(tsv(a.out + '/RESULT.tsv')); z = {r[0]: r for r in k}
    if len(k) > len(z):                                          # a file that an earlier call left out or that stopped then: only its last line stays
        with open(a.out + '/RESULT.tsv.part', 'w', encoding='utf-8') as f: f.writelines('\t'.join(r) + '\n' for r in z.values())
        os.replace(a.out + '/RESULT.tsv.part', a.out + '/RESULT.tsv')
    c = collections.Counter(r[1] for r in z.values()); v = [r for r in z.values() if r[1] in GOOD]
    print(f'accepted by Lean {len(v):,}: ' + ', '.join(f'{c[w]:,} {w}' for w in GOOD if c[w]) + f'; NOT accepted {c["FAILED"]:,}' + (f'; WITHOUT A THEOREM {c["NO THEOREM"]:,} (a search left a part open; the next call of build asks them again)' if c['NO THEOREM'] else '') + f'; left out {c["LEFT OUT"]:,}' + (f'; STOPPED {c["STOPPED"]:,}: nothing is said about them, call build again, with fewer --jobs or on a machine with more memory' if c['STOPPED'] else ''))
    if v: print(f'processor hours {sum(float(r[3]) for r in v) / 3600:.2f}, longest file {max(float(r[3]) for r in v):.0f} processor seconds, largest memory {max(int(r[4]) for r in v) / 1024:.1f} GB')
    k = [r for r in z.values() if r[1] == 'LEFT OUT' and r[5].startswith('Lean starts')]
    if k: print(f'{len(k):,} of the files left out wait for a search program that Lean starts, for instance {k[0][0]}: {planners(a)}. Then call build once more')
    for w in ('ACCEPTED', 'NO THEOREM', 'FAILED', 'STOPPED'):
        for r in [r for r in z.values() if r[1] == w][:5]: print(' ', w, r[0], r[5])
p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter); p.add_argument('step', choices=('fetch', 'plan', 'texts', 'build', 'report')); p.add_argument('out'); p.add_argument('names', nargs='*')
p.add_argument('--lists'); p.add_argument('--lake'); p.add_argument('--jobs', type=int, default=max(1, (os.cpu_count() or 2) // 4)); p.add_argument('--minutes', type=int, default=600, help='time limit for one file'); p.add_argument('--idle', type=float, default=30, help='texts: a program that stands still for so many minutes is ended')
p.add_argument('--packs', action='store_true', help='plan: a text that a program writes but that lies in a pack too is taken out of the pack; on a plan that is there already only what is still missing or has another sum'); p.add_argument('--map'); p.add_argument('--root', default=HERE); p.add_argument('--lean'); p.add_argument('--lean-path'); p.add_argument('--source'); p.add_argument('--from', dest='source_of', help='fetch: a folder or an address with the files of packs.tsv, in place of GitHub and Zenodo'); a = p.parse_args()
if not a.lists:                                                # the folder that the step plan was given for this OUT, else the folder files of this repository
    x = os.path.join(a.out, 'LISTS_AT.txt'); x = open(x, encoding='utf-8').read().strip() if os.path.exists(x) else ''; a.lists = x if x and os.path.isdir(x) else os.path.join(HERE, '..', 'files')
for x, y in (('of this folder', a.root), ('OUT', a.out), ('of the lists', a.lists)):
    if re.search(r'[\s:]', os.path.abspath(y)): p.error(f'the path {x} holds a blank or a colon ({os.path.abspath(y)}). Shell scripts and lists of folders are cut there; please take a path without them.')
if a.step == 'plan' and not a.names and not (a.packs and os.path.exists(a.out + '/WANTED.txt')): p.error('plan needs a name')
if a.step == 'build' and not a.lake and not (a.lean and a.lean_path): p.error('build needs --lake, or --lean and --lean-path')
{'fetch': fetch, 'plan': plan, 'texts': texts, 'build': build, 'report': report}[a.step](a)
