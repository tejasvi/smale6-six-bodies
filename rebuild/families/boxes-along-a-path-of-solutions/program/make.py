"""make.py MODULE OUT: writes the Lean texts of one path of solutions, all of them in one call: RCB<b>.HOC41.P<i>X1RUp.Box<k> and P<i>X1RDn.Box<k> (the boxes of both legs), P<i>TubeData and P<i>X1RPathC. i is the number of a line of data/start_solutions.txt (the first is 0), b only names the group in which the path was built. If MODULE is a box, only its own leg is computed."""
import os, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data'); MOD, OUT = sys.argv[1], os.path.abspath(sys.argv[2])
m = re.fullmatch(r'(RCB\d+)\.HOC41\.P(\d+)(?:X1R(Up|Dn)\.Box\d+|TubeData|X1RPathC)', MOD)
if not m: sys.exit('not a name of this family: ' + MOD)
TEXTS = set(open(os.path.join(DATA, 'other_form.txt')).read().split())          # names of which our list has another form than this program writes: they go out as texts
if MOD in TEXTS: print(MOD, 'goes out as a text: our list has another form of it than this program writes', file=sys.stderr); sys.exit(4)
HAVE = os.path.join(OUT, *MOD.split('.')) + '.lean'
if os.path.exists(HAVE): print(MOD, 'stands there already', file=sys.stderr); sys.exit(0)          # files are put in place whole, by one step
root, row, leg = m.groups(); legs = [leg] if leg and not os.environ.get('WHOLE') else ['Up', 'Dn']; pre = '%s.HOC41.P%s' % (root, row)
env = dict(os.environ, GEN_MAXBOX='300', GEN_CRAWL_N='20', GEN_CRAWL_FRAC='0.05', PROGROOT=os.path.join(DATA, 'ref')); run = lambda *a: [sys.executable, '-B', os.path.join(HERE, a[0])] + list(a[1:])
PARTS = {}          # legs whose bounds have more than eight parts, or that were followed with another setting
for l in open(os.path.join(DATA, 'parts.tsv')): q = l.rstrip('\n').split('\t'); PARTS[q[0]] = (q[1], dict(w.split('=') for w in q[2].split()) if len(q) > 2 else {})
with tempfile.TemporaryDirectory() as W:
    P = [(L, subprocess.Popen(run('gen_ho_chain_v4k.py', os.path.join(HERE, 'rcx1r_v1.py'), os.path.join(DATA, 'start_solutions.txt'), row, '10', '5', '2', '1000' if L == 'Up' else '1/10000', PARTS.get(pre + 'X1R' + L, ('', {}))[1].get('FIRST_STEP', '0.09'), os.path.join(W, L), row), env=dict(env, **PARTS.get(pre + 'X1R' + L, ('', {}))[1]), stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)) for L in legs]
    for L, p in P:
        e = p.communicate()[1]
        if p.returncode: sys.exit('leg %s ended with a fault: %s' % (L, e[-300:]))
    T = os.path.join(W, 'out')
    for L in legs:
        chain = os.path.join(W, L); more = PARTS.get(pre + 'X1R' + L, ('',))[0]
        if more: subprocess.run(run('hull_parts.py', chain, chain + '_parts', more), env=env, check=True); chain += '_parts'
        subprocess.run(run('emit_ho_chain_v7.py', chain, T, pre + 'X1R' + L, 'RC.HOProg4.X1R'), env=env, check=True, stdout=subprocess.DEVNULL)
        if more: os.remove(os.path.join(T, *(pre + 'X1R' + L).split('.'), 'Window.lean'))
    if len(legs) == 2: subprocess.run(run('emit_tube_v6.py', 'path', T, 'RC.Slabs.XS100', '100', os.path.join(W, 'Up'), os.path.join(W, 'Dn'), pre + 'X1RUp', pre + 'X1RDn', pre + 'TubeData', pre + 'X1RPathC', '5'), env=env, check=True, stdout=subprocess.DEVNULL)
    for r, _, fs in os.walk(T):
        for f in fs:
            n = os.path.relpath(os.path.join(r, f), T)
            if n[:-5].replace(os.sep, '.') in TEXTS: continue          # the list has another form of this file
            q = os.path.join(OUT, n); os.makedirs(os.path.dirname(q), exist_ok=True); shutil.copyfile(os.path.join(r, f), q + '.%d' % os.getpid()); os.replace(q + '.%d' % os.getpid(), q)
