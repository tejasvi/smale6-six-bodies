import sys, os, io, json, re, runpy; sys.dont_write_bytecode = True
TK = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'kernel') + '/'; PK = TK + 'pk2fast'
if PK not in sys.path: sys.path.append(PK)
import emit_lean_v4 as E4
MEM = {}; E4.write_new = lambda p, t, *a, **k: MEM.__setitem__(str(p), t)
def emit(cert, cls, m, tmpd):
    tmp = '%s/emit_%d.cert.json' % (tmpd, os.getpid()); json.dump(cert, open(tmp, 'w')); MEM.clear(); av = sys.argv; so = sys.stdout; sys.argv = ['emit', tmp, 'ChartR0CollMix%sV1' % cls[3], m, '/MEM']; sys.stdout = io.StringIO(); pa = list(sys.path)
    try: runpy.run_path(PK + '/emit_lean1_v2dc.py', run_name='__main__')
    except SystemExit as e:
        if e.code not in (None, 0): raise RuntimeError('emit failed %s' % e.code)
    finally: sys.argv = av; sys.stdout = so; sys.path[:] = pa
    own = {'PK2.%s%s' % (m, s) for s in ('', 'K', 'R', 'T')}; imp, body = [], []
    std = re.search(r'def pcs : [^\n]*:= \[\[\(\(0, 0, 0\), \(-?\d+\)\), \(\(1, 0, 0\), \(-?\d+\)\)\],\s*\[\(\(0, 0, 0\), \(-?\d+\)\), \(\(0, 1, 0\), \(-?\d+\)\)\],\s*\[\(\(0, 0, 0\), \(-?\d+\)\), \(\(0, 0, 1\), \(-?\d+\)\)\]\]\n', MEM['/MEM/%s.lean' % m])
    pg = MEM['/MEM/%s.lean' % m]; a_ = pg.find('def insOKb : Ins → Bool\n'); b_ = pg.find('\nend PK2.%s' % m); short = 0 <= a_ < b_ and 'theorem progOK_of_b (p : List Ins)' in pg[a_:b_] and pg[a_:b_].count('theorem') == 1 and pg[a_:b_].count('def ') == 1 and 'progOK_of_b prog (by decide +kernel)' in MEM['/MEM/%sK.lean' % m]
    if short: MEM['/MEM/%s.lean' % m] = pg[:a_] + pg[b_ + 1:]
    for s in ('', 'K', 'R', 'T'):
        for q in MEM['/MEM/%s%s.lean' % (m, s)].splitlines():
            if short and s == 'K' and q == 'theorem prog_ok : ProgOK prog := progOK_of_b prog (by decide +kernel)':
                q = 'theorem prog_ok : ProgOK prog := PK2.ProgOKV1.progOK_of_b prog (by decide +kernel)'; imp.append('PK2.ProgOKV1')
            z = re.match(r'^(theorem hpcs : .*inMF (K8|K10|K12) \(pcs\.getD i \[\]\) = true) := by decide \+kernel$', q) if s == 'K' and std else None
            if z: q = '%s := PK2.StdPcsV1.hpcs_std %s PK2.StdPcsV1.mem_%s _ _ _ _ _ _' % (z.group(1), z.group(2), z.group(2)); imp.append('PK2.StdPcsV1')
            g = re.match(r'^import\s+(\S+)\s*$', q)
            if g:
                if g.group(1) not in own: imp.append(g.group(1))
            elif not re.match(r'^(set_option\s+(autoImplicit|maxRecDepth|maxHeartbeats)\b|#print axioms|/-!)', q): body.append(q)
    out, skip = [], False
    for q in body:
        if q.startswith('Program `buildProg1') or q.startswith('Existence of the zero') : continue
        out.append(q)
    return list(dict.fromkeys(imp)), out
