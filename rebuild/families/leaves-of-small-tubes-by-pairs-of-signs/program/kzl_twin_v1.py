#!/usr/bin/env python3
"""kzl_twin_v1.py: exact twin, data and Lean text of KZL.T1V1.leafT1 (T1 sign pair by sign pair on a piece of a tube certificate; no matrix, no energy, no rotation).
  c = certificate as a dict (G E rhoC ucR ucI xA xB uPolys rd ..., whole numbers); a, b = corners of the piece, whole numbers, unit 2^-64 of the tube parameters x
  piece(c, a, b)          certificate piece (Lean: P : Pc = xA xB uPolys rd of it)
  test(cp)                ('ok', B) or ('fail', reason, code or None);  cp = piece(...)
  leaf_text(cn, cp, B, a, b)   lines of one leaf (inside its own namespace): P, F.., B, theorem leaf : KOnR T1P cn a b
Test of a whole batch file (one form): kzl_twin_v1.py BATCH.jsonl[.zst] OUT.jsonl LANES DEPTH   (one line per H leaf: whole | pieces | parts that pass and parts left)"""
import sys, os, json, math, cmath, time, multiprocessing as mp
os.environ['T1'] = '0'; sys.dont_write_bytecode = True; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.set_int_max_str_digits(0)
import importlib.util
sp = importlib.util.spec_from_file_location('t3orig', HERE + '/t3_twin_v8.py'); T0 = importlib.util.module_from_spec(sp); sp.loader.exec_module(T0)
import yp_twin_v1 as Y, pc_emit_v7 as PC
T, H, S = Y.T, Y.H, Y.S; cx, dy, cok, qnz, qmul, qsub = Y.cx, Y.dy, Y.cok, Y.qnz, Y.qmul, Y.qsub
def fix(c): return {k: ([int(x) for x in v] if isinstance(v, list) else v) for k, v in c.items()}
def box(c): return tuple(max(0, x - y) for x, y in zip(c['xA'], c['xB'])), tuple(x + y for x, y in zip(c['xA'], c['xB']))
def piece(c, a, b): return PC.piece(c, a, b)
def test(cp):
    Dm = T0.tubeM(cp); Q = T.baseDM(Dm)
    bad = [k for k, v in Q.items() if not cok(v)]
    if bad: return 'fail', 'base', None
    try: r0, r = H.rdat6(Q['R'], Q['iR'], Q['R02'], Q['R03']); r1, s = H.rdat6(Q['R'], Q['iR'], Q['R12'], Q['R13'])
    except (H.Fail, Y.Q2.Fail, T.Fail): return 'fail', 'roots', None
    if not (r[0] and s[0]): return 'fail', 'roots', None
    B = dict(r0=r0, r1=r1); P6 = (None,) * 6; some = False
    for k, (z0, z1, o0, o1) in enumerate(T.ORI(r, s)):
        nm = 'p%d%d' % (k >> 1, k & 1); B[nm] = None
        if qnz(qsub(qmul(qsub(z0, z1), qmul(Q['R'], qsub(o0, o1))), qmul(Q['r01'], Q['S'])), 0): continue
        some = True; Zq = T.ZHq(Q, z0, z1)
        if min(abs(cx(x)) for x in Zq) < 1e-12: return 'fail', 'centre', None
        y = [dy(1 / cmath.sqrt(cx(x))) for x in Zq]; pr = Pq(Q, Zq, y)
        if not pr.oky: return 'fail', 'y', None
        W = [cx(pr.psq(c)) for c in range(16)]; od = sorted(range(64), key=lambda j: abs(cmath.phase(1j * W[Y.ORB[j][0]] / W[Y.ORB[j][1]])) if W[Y.ORB[j][1]] else 0); L = [None] * 64
        for j in od:
            a, b = Y.ORB[j]; c = [(False, a, b), (True, b, 15 - a)]; c.sort(key=lambda w: abs(W[w[1]]) - abs(W[w[2]]))
            for fl, a_, b_ in c:
                cq, m, _ = Y.t1(pr, a_, b_)
                if cq is not None: L[j] = (fl, cq); break
            if L[j] is None: return 'fail', 'T1', (k, a, b)
        B[nm] = dict(y=y, l=L)
    return ('ok', B, None) if some else ('fail', 'no pairing', None)
class Pq:
    """the T1 part of H.Pr"""
    def __init__(s, Q, Zq, y): s.Q = Q; s.y = [Y.Dz.qrsq(Zq[k], y[k]) for k in range(4)]; s.oky = all(cok(v) for v in s.y); s.w = {}; s.iw = {}; s.iv = {}; s.qc = {}; s.z = {}
    psq = H.Pr.psq; q = H.Pr.q; nz = H.Pr.nz
def dataL(B):
    o = ''; nm = []
    for q in ('p00', 'p01', 'p10', 'p11'):
        p = B[q]
        if p is None: nm.append('KZL.PL.non'); continue
        o += 'noncomputable def F%s : KZL.PL := .free ⟨false, %s, KZL.zc5, %s, %s⟩\n  [%s]\n' % (q, ', '.join(Y.zs(y) for y in p['y']), Y.N5, Y.N5, ', '.join('(%s, %s)' % (Y.bo(f), Y.zs(c)) for f, c in p['l'])); nm.append('F' + q)
    return o + 'noncomputable def B : KZL.BL := ⟨%s, %s, %s⟩\n' % (Y.rdS(B['r0']), Y.rdS(B['r1']), ', '.join(nm))
def leaf_text(cn, cp, B, a, b):
    t3 = lambda v: '(%d, %d, %d)' % tuple(v)
    return 'noncomputable def P : Pc := ⟨%s⟩\n%stheorem leaf : KOnR GBC127A1.TP.T1P %s %s %s := KZL.leafT1 P B (by decide +kernel)\n' % (', '.join(Y.ls(cp[k]) for k in ('xA', 'xB', 'uPolys', 'rd')), dataL(B), cn, t3(a), t3(b))
HEAD = 'import KZL.T1V1\n%s\nset_option autoImplicit false\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\nopen LBHCNK LBHCNK.HT2 LBHCNK.Q2 R3A3E1B.T3A LBHCNT\n\n'
def axis(c, a, b):
    import dz_dear_v2 as D2
    return D2.ends(c, a, b)
def cover(c, a, b, depth):
    """list of (a, b, ok): halves along the axis of the largest change until the T1 leaf passes or the depth is used up"""
    r = []; todo = [(a, b, 0)]
    while todo:
        a, b, d = todo.pop()
        try: st = test(piece(c, a, b))
        except Exception as ex: st = ('fail', 'EXC ' + type(ex).__name__, None)
        if st[0] == 'ok' or d >= depth: r.append((a, b, st[0] == 'ok', d, None if st[0] == 'ok' else st[1])); continue
        k = axis(c, a, b); m = (a[k] + b[k]) // 2; b1 = list(b); b1[k] = m; a2 = list(a); a2[k] = m; todo += [(a, tuple(b1), d + 1), (tuple(a2), b, d + 1)]
    return r
def lv(t):
    if 'ch' in t:
        for x in t['ch']: yield from lv(x)
    else: yield t
def job(x):
    hd, c, depth = x; t0 = time.time(); c = fix(c); a, b = box(c); r = cover(c, a, b, depth); ok = [w for w in r if w[2]]; no = [w for w in r if not w[2]]
    return dict(hd, pieces=len(r), ok=len(ok), left=len(no), left_volume=round(sum(.5 ** w[3] for w in no), 4), why=sorted({w[4] for w in no}), parts=[(w[0], w[1], int(w[2])) for w in r], sec=round(time.time() - t0, 1))
def lines(f):
    """the H leaves of a file: batch lines, or lines with cert and cells"""
    import subprocess
    if f.endswith('.zst'): pr = subprocess.Popen(['zstd', '-dcq', f], stdout=subprocess.PIPE); it = (l.decode() for l in pr.stdout)
    else: it = open(f)
    for l in it:
        if l.strip(): yield l
def jobs(x):
    l, depth, skip = x; d = json.loads(l); out = []
    if 'cells' in d and 'cert' in d and 'tree' not in d:
        if d['zero'] in skip: return []
        return [job((dict(zero=d['zero'], batch=d.get('batch'), node=d['node'], leaf=d['leaf'], cells=d['cells']), d['cert'], depth))]
    i = 0
    for t in ([s['tree'] for s in d['subs']] if 'subs' in d else [d['tree']]):
        for x in lv(t):
            i += 1
            if x['kind'] == 'H': c = x.get('cert'); c = d['cert'] if c == 'OLD' or c is None else c; out.append(job((dict(zero=d['zero'], node=d['node'], leaf=i, cells=x['number']), c, depth)))
    return out
if __name__ == '__main__':
    import collections
    f = sys.argv[1]; depth = int(sys.argv[4]); skip = set(sys.argv[5].split(',')) if len(sys.argv) > 5 else set(); z = collections.defaultdict(lambda: [0] * 6); t0 = time.time(); nl = 0
    def show(tag): print(tag, '%.0f s' % (time.time() - t0), ' | '.join('%s: H leaves %d, closed by T1 alone %d with %d pieces; cells %d, saved %d; T1 pieces in the others %d' % (k, *v) for k, v in sorted(z.items())), flush=True)
    with mp.Pool(int(sys.argv[3]), maxtasksperchild=8) as P, open(sys.argv[2], 'w') as o:
        for R in P.imap_unordered(jobs, ((l, depth, skip) for l in lines(f)), chunksize=2):
            for r in R: o.write(json.dumps(r) + '\n'); c = r['left'] == 0; q = z[r['zero']]; q[0] += 1; q[1] += c; q[2] += r['pieces'] * c; q[3] += r['cells']; q[4] += r['cells'] * c; q[5] += r['ok'] * (not c); nl += 1
            o.flush()
            if nl and nl % 1000 < len(R): show('so far')
    show('END')
