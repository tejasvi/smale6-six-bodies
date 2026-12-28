"""make.py MODULE OUT: writes the Lean texts of one leg of a path of solutions, all in one call: RCC147.<leg>.Box<k>, RCC147.<leg>.Window, RCC147A.<leg>.TubeData, RCC147A.<leg>.PathC, and the two files that all legs share, RCC147.Prog.E2wPos (the equations) and RCC147A.Slabs.XSE2 (the slabs of the parameter).
Legs: E2p_r<i>, M2_r<i>, O2p_r<i> start at t = 1/2 (line i of data/start_half.txt, the first is 0) and run to 1/64, -1/4 and 63/64; N2p_r<i>, Q2p_r<i> start at t = -1/4 (data/start_minus_quarter.txt) and run to -1/64 and -31/64. M2 is made of two halves that meet at t = 0."""
import json, os, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); LIB = os.path.join(HERE, 'lib'); DATA = os.path.join(os.path.dirname(HERE), 'data'); MOD, OUT = sys.argv[1], os.path.abspath(sys.argv[2])
NAME = 'RCC147.Q2p_r99.Box0' if MOD in ('RCC147.Prog.E2wPos', 'RCC147A.Slabs.XSE2') else MOD          # the shortest leg brings the two shared files
m = re.fullmatch(r'RCC147(?:\.((E2p|M2|O2p|N2p|Q2p)_r(\d+))\.(?:Box\d+|Window)|A\.((E2p|M2|O2p|N2p|Q2p)_r(\d+))\.(?:TubeData|PathC))', NAME)
if not m: sys.exit('not a name of this family: ' + MOD)
leg, kind, i = [x for x in m.groups() if x]; half, quarter, turned = 'start_half.txt', 'start_minus_quarter.txt', 'start_minus_quarter_turned.txt'; LEGS = set(open(os.path.join(DATA, 'legs.txt')).read().split())
if leg not in LEGS: sys.exit('no such leg: ' + leg)
j = dict(l.split() for l in open(os.path.join(DATA, 'turned.tsv'))).get(i)
HAVE = os.path.join(OUT, *MOD.split('.')) + '.lean'
if os.path.exists(HAVE): print(MOD, 'stands there already', file=sys.stderr); sys.exit(0)          # files are put in place whole, by one step
# program, table of start values, its line, start and end of t, the smallest scale of t for the width of a box
S = {'E2p': [('v4f', half, i, '1/2', '1/64', '0')], 'O2p': [('v4g', half, i, '1/2', '63/64', '0')], 'N2p': [('v4zh', quarter, i, '-1/4', '-1/64', '1/64')], 'Q2p': [('v4zh', quarter, i, '-1/4', '-31/64', '1/2')],
     'M2': [('v4z', half, i, '1/2', '0', '1/64'), ('v4zh', turned, j, '-1/4', '0', '1/64')]}[kind]


def run(what, *a):
    r = subprocess.run([sys.executable, '-I', '-B'] + list(a), capture_output=True, text=True)
    if r.returncode: sys.exit('%s: %s' % (what, r.stderr[-300:]))


with tempfile.TemporaryDirectory() as W:
    P = []
    for n, (v, start, line, c0, c1, floor) in enumerate(S):
        P.append((n, subprocess.Popen([sys.executable, '-B', os.path.join(LIB, 'gen_ho_chain_%s.py' % v), os.path.join(LIB, 'caseII_E2w_pos_v1.py'), os.path.join(DATA, start), line, '10', '5', c0, c1, '0.09', os.path.join(W, 'part%d' % n), leg], env=dict(os.environ, GEN_CFLOOR=floor), stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)))
    for n, p in P:
        e = p.communicate()[1]
        if p.returncode: sys.exit('part %d ended with a fault: %s' % (n, e[-300:]))
    C, T = os.path.join(W, leg), os.path.join(W, 'out'); os.mkdir(C)
    json.dump(dict(json.load(open(os.path.join(W, 'part0', 'meta.json'))), branch=leg, **({'c0': '1/2', 'c1': '-1/4'} if kind == 'M2' else {})), open(os.path.join(C, 'meta.json'), 'w'))
    open(os.path.join(C, 'boxes.jsonl'), 'w').write(''.join(open(os.path.join(W, 'part%d' % n, 'boxes.jsonl')).read() for n in range(len(S))))
    run('no texts of the boxes', os.path.join(LIB, 'emit_ho_nosat_v1.py'), C, T, 'RCC147.' + leg, 'RCC147.Prog.E2wPos')
    run('no texts of the whole leg', os.path.join(LIB, 'path_windows.py'), C, T, leg)
    for r, _, fs in os.walk(T):
        for f in fs:
            q = os.path.join(OUT, os.path.relpath(os.path.join(r, f), T)); os.makedirs(os.path.dirname(q), exist_ok=True); shutil.copyfile(os.path.join(r, f), q + '.%d' % os.getpid()); os.replace(q + '.%d' % os.getpid(), q)
if not os.path.exists(HAVE): sys.exit('the leg %s has no file %s' % (leg, MOD))
