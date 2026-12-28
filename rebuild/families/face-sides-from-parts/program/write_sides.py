#!/usr/bin/env python3
"""write_sides.py WHAT OUT [JOBS]

Writes the Lean texts PJF.MC.* (certificates on parts of a tube's box) and PJF.MS.* (one side of a face tube, closed on
every part and joined) of input 3.

WHAT   one module name; or list:FILE, all modules named in FILE, one a line; or side:<tube><side>, all files of one side;
       or ALL, all sides
OUT    root of the Lean sources; <OUT>/PJF/MC/..lean and <OUT>/PJF/MS/..lean are written there
JOBS   number of sides at a time for list: and ALL (default 1); each side is computed once

Read: data/sides.tsv (one line a side: tube with side letter, form, tree), data/rows (the equations of the 33 charts), and the
finished tube PK2.<tube>, which is a namespace of the module SMT.<cell>.<B|Q><nnn>: its text is taken from
<OUT>/SMT/<cell>/<B|Q><nnn>.lean, for the samples from data/tubes/<tube>.lean.

The form of a side has three letters.
  1  name of the intermediate file in the head of a certificate: e = one name a part, f = one name a side
  2  h = the last check of a certificate goes over CSPK.hpcs_any, - = plain
  3  s = the checks td8, td, tr, cut of the side go over the tactic cspk, j = the certificates stand in the side module
     itself (there are no modules PJF.MC for it), - = plain
"""
import json, os, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
RUNG = {'': None, 'a': '8,3,10,6', 'b': '10,6,12,8', 'c': '8,5,12,8', 'd': '10,7,12,8'}
KIND = {'+': 'sign', '0': 'ZR'}
OPT = re.compile(r'set_option\s+(autoImplicit|linter\.all|maxRecDepth|maxHeartbeats)\b')


def table():
    t = {}
    for l in open(os.path.join(DATA, 'sides.tsv')):
        if l.startswith('#') or not l.strip():
            continue
        name, form, tree = l.rstrip('\n').split('\t')
        t[name] = (form, tree)
    return t


def leaves(tree):
    """'s0c1+a' = the part s0c1, test 'sign', ladder step a"""
    out = []
    for w in tree.split():
        m = re.match(r'^((?:[scx][01])*)([+0])([abcd]?)$', w)
        # a path ends in a digit and the test may be '0': the pattern above takes pairs letter + digit first
        out.append([m.group(1), KIND[m.group(2)], '', '', RUNG[m.group(3)]])
    return out


def decimal(s):
    """some tubes stand in the proof with their numbers as `nat_lit 0x..`; the writer reads decimal ones"""
    return re.sub(r'\bnat_lit (0x[0-9a-fA-F]+|\d+)', lambda m: str(int(m.group(1), 0)), s)


def finished_tube(tube, out):
    m = re.match(r'^(C\d+F\d+[A-Z]*?)([TQ])(\d+)$', tube)
    rel = 'SMT/%s/%s%03d.lean' % (m.group(1), 'B' if m.group(2) == 'T' else 'Q', int(m.group(3)) // 10)
    p = os.path.join(out, rel)
    if os.path.exists(p):
        s = open(p, encoding='utf-8').read()
        a = s.index('namespace PK2.%s\n' % tube)
        e = 'end PK2.%s' % tube
        return decimal(s[a:s.index(e, a) + len(e)] + '\n')
    q = os.path.join(DATA, 'tubes', tube + '.lean')
    if os.path.exists(q):
        return decimal(open(q, encoding='utf-8').read())
    raise RuntimeError('the text of the finished tube is missing: write %s first (modules SMT)' % p)


def run_writer(name, tree, out, work):
    """all files of one side as the writer gives them; returns {module: text}"""
    tube, side = name[:-1], name[-1]
    os.makedirs(os.path.join(work, 'seg'))
    open(os.path.join(work, 'seg', tube + '.lean'), 'w', encoding='utf-8').write(finished_tube(tube, out))
    rec = dict(tube=tube, side=side, ok=1, tree=leaves(tree))
    open(os.path.join(work, 'tree.jsonl'), 'w').write(json.dumps(rec) + '\n')
    env = dict(os.environ, OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1', FEXT=HERE, PK2FAST=HERE, TRUNC='6', DEG='6',
               PR10='10,7,12,8;12,8,12,8;10,6,12,8;8,6,12,8;8,5,12,8;8,3,10,6', HP_REFINE='1' if tube.startswith('C1F0T') else '0')
    r = subprocess.run([sys.executable, '-B', os.path.join(HERE, 'pj_side.py'), os.path.join(work, 'tree.jsonl'), tube, side, os.path.join(work, 'seg'),
                        os.path.join(DATA, 'rows'), os.path.join(work, 'o')], env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    ms = os.path.join(work, 'o', 'PJF', 'MS', name + '.lean')
    if r.returncode or not os.path.exists(ms):
        raise RuntimeError('side %s was not written: %s' % (name, (r.stderr or r.stdout).decode('utf-8', 'replace')[-400:]))
    files = {'PJF.MS.' + name: open(ms, encoding='utf-8').read()}
    mc = os.path.join(work, 'o', 'PJF', 'MC')
    for f in sorted(os.listdir(mc)):
        files['PJF.MC.' + f[:-5]] = open(os.path.join(mc, f), encoding='utf-8').read()
    return files


def behind_imports(text, line):
    L = text.split('\n')
    k = max(i for i, l in enumerate(L) if l.startswith('import '))
    return '\n'.join(L[:k + 1] + [line] + L[k + 1:])


def one_name_a_part(text, name, module):
    return text.replace('tmp_%s.cert.json' % name, 'PJ%s.cert.json' % module[len('PJF.MC.'):])


def fast_hpcs(text):
    text = re.sub(r'(?m)^(theorem hpcs : .*) := by decide \+kernel$', r'\1 := CSPK.hpcs_any (by decide +kernel)', text)
    return behind_imports(text, 'import CSPK.LinV2')


def fast_side(text):
    text = re.sub(r'(?m)^(theorem (?:td8|td|tr|cut) : .*) := by decide \+kernel$', r'\1 := by cspk', text)
    return behind_imports(text, 'import CSPK.TacV1')


def split_imports(t):
    imp, rest, head = [], [], True
    for l in t.split('\n'):
        m = re.match(r'import\s+(\S+)\s*$', l)
        if m and head:
            imp.append(m[1])
        else:
            if l.strip() and not m:
                head = False
            rest.append(l)
    return imp, '\n'.join(rest)


def joined(side_text, certs):
    """one module: every certificate in a section of its own, then the side"""
    imp, side = split_imports(side_text)
    mcs = [m for m in imp if m.startswith('PJF.MC.')]
    I, body = [], []
    for i, m in enumerate(mcs):
        a, b = split_imports(certs[m])
        I += [x for x in a if x not in I]
        b = '\n'.join(l for l in b.split('\n') if not OPT.match(l))
        body.append('section MCpart%d\n%s\nend MCpart%d\n' % (i, b, i))
    I += [x for x in imp if x not in mcs and x not in I]
    return (''.join('import %s\n' % x for x in I) +
            '\nset_option autoImplicit false\nset_option linter.all false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\n'
            '/-! merged by e1Lead2 merge_mods_v1.py: %s, then the side module -/\n\n' % ', '.join(mcs) + '\n'.join(body) + '\n' +
            '\n'.join(l for l in side.split('\n') if not OPT.match(l)))


def in_form(files, name, form):
    ms = 'PJF.MS.' + name
    out = {}
    for m, t in files.items():
        if m != ms:
            if form[0] == 'e':
                t = one_name_a_part(t, name, m)
            if form[1] == 'h':
                t = fast_hpcs(t)
            out[m] = t
    s = files[ms]
    if form[2] == 'j':
        return {ms: joined(s, out)}
    out[ms] = fast_side(s) if form[2] == 's' else s
    return out


def side(name, form, tree, out, only=None):
    os.makedirs(out, exist_ok=True)
    work = tempfile.mkdtemp(prefix='.side_', dir=out)
    try:
        files = in_form(run_writer(name, tree, out, work), name, form)
    finally:
        shutil.rmtree(work, ignore_errors=True)
    if only is not None and not only <= set(files):
        raise RuntimeError('not a file of side %s: %s' % (name, ' '.join(sorted(only - set(files))[:3])))
    n = 0
    for m, t in files.items():
        if only is None or m in only:
            p = os.path.join(out, *m.split('.')) + '.lean'
            os.makedirs(os.path.dirname(p), exist_ok=True)
            open(p, 'w', encoding='utf-8').write(t)
            n += 1
    return n


def side_of(module, T):
    """the side to which a module belongs"""
    if module.startswith('PJF.MS.') and module[7:] in T:
        return module[7:]
    if module.startswith('PJF.MC.'):
        t = module[7:].split('P')[0]
        return next((t + s for s in 'AB' if t + s in T), None)
    return None


def many(todo, T, out, jobs):
    """todo: {side: set of modules, or None for all of its files}; goes on when a side cannot be written, says so at the end"""
    bad = []

    def one(k):
        try:
            return side(k, T[k][0], T[k][1], out, todo[k])
        except Exception as e:
            bad.append('%s: %s' % (k, e))
            return 0
    with ThreadPoolExecutor(jobs) as ex:
        n = sum(ex.map(one, sorted(todo)))
    print('sides', len(todo), 'files', n, 'sides not written', len(bad))
    if bad:
        sys.exit('\n'.join(sorted(bad)[:20]))


def main():
    what, out = sys.argv[1], os.path.abspath(sys.argv[2])
    jobs = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    T = table()
    if what == 'ALL':
        many({k: None for k in T}, T, out, jobs)
        return
    if what.startswith('side:'):
        many({what[5:]: None}, T, out, 1)
        return
    if what.startswith('list:'):
        names = [l.split()[0] for l in open(what[5:]) if l.strip()]
    else:
        names = [what]
    todo = {}
    for m in names:
        k = side_of(m, T)
        if k is None:
            sys.exit('not a module of this folder: ' + m)
        todo.setdefault(k, set()).add(m)
    many(todo, T, out, jobs)


if __name__ == '__main__':
    main()
