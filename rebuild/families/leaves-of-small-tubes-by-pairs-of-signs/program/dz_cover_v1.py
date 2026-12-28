#!/usr/bin/env python3
"""dz_cover_v1.py: adaptive cover of a pair cell (table of pair tubes) by leaves of the pack 'T1 without matrix, else H / T3', both zeros.
usage: dz_cover_v1.py ID OUT LANES SECONDS [MINW]"""
import sys, os, json, math, cmath, time, multiprocessing as mp
sys.dont_write_bytecode = True; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.set_int_max_str_digits(0)
import dz_twin_v1 as Dz, dz_float_v1 as F
T, H, M, Q2, S = Dz.T, Dz.H, Dz.M, Dz.Q2, Dz.S
qmul, qadd, qsub, qcst, qwid, qsup, qrsq, qinv, cok, cx, dy, k0, ONE, qnz = Dz.qmul, Dz.qadd, Dz.qsub, Dz.qcst, Dz.qwid, Dz.qsup, Dz.qrsq, Dz.qinv, Dz.cok, Dz.cx, Dz.dy, Dz.k0, Dz.ONE, Dz.qnz
def reps(pr):
    done = set(); R = []
    for i in range(256):
        if i in done: continue
        a, b = i % 16, i // 16; O = [(a, b), (b, 15 - a), (15 - a, 15 - b), (15 - b, a)]; done.update(x + 16 * w for x, w in O); O.sort(key=lambda c: abs(cx(pr.psq(c[0]))) - abs(cx(pr.psq(c[1])))); R.append(O)
    return R
def t1try(pr, O):
    best = -9.
    for a, b in O[:2]:
        if not pr.nz(b): continue
        q = pr.q(a, b)
        if not cok(q): continue
        cq = k0(q); d = qsub(q, qcst(cq)); m = max(abs(cq[1]) / (T.jIm(d) + 1), -cq[0] / (T.jRe(d) + 1)); best = max(best, m)
        if T.t1Ex(q, cq): return True, m, (a, b)
    return False, best, O[0]
def pack2(Dm, rot, its=(2, 3)):
    """('ok', kind, info) or ('fail', reason, info)"""
    Q, P6, E = H.front(Dm, 10 + rot); info = dict(n={}, worst={}); bad = [k for k, v in Q.items() if not cok(v)] + [i for i, v in enumerate(P6) if not cok(v)]
    if bad: return 'fail', 'base ' + ' '.join(map(str, bad))[:60], info
    try: r0, r = H.rdat6(Q['R'], Q['iR'], Q['R02'], Q['R03']); r1, s = H.rdat6(Q['R'], Q['iR'], Q['R12'], Q['R13'])
    except (H.Fail, Q2.Fail, T.Fail) as ex: return 'fail', 'roots ' + str(ex)[:60], info
    info['rad'] = max(r[1][1], s[1][1]) / S; B = None; kinds = []
    for k, (z0, z1, o0, o1) in enumerate(T.ORI(r, s)):
        if qnz(qsub(qmul(qsub(z0, z1), qmul(Q['R'], qsub(o0, o1))), qmul(Q['r01'], Q['S'])), 0): continue
        x0, x1 = qmul(Q['R'], o0), qmul(Q['R'], o1); Zq = T.ZHq(Q, z0, z1)
        if min(abs(cx(x)) for x in Zq) < 1e-12: return 'fail', 'body at centre', info
        y = [dy(1 / cmath.sqrt(cx(x))) for x in Zq]; pr = H.Pr(Q, P6, z0, z1, x0, x1, dict(big=0, y=y))
        if not pr.oky: return 'fail', 'y', info
        op = []
        for O in reps(pr):
            ok, m, c = t1try(pr, O)
            if ok: info['n']['T'] = info['n'].get('T', 0) + 1; info['worst']['T'] = min(info['worst'].get('T', 9e9), m)
            else: op.append((m, O))
        if not op: kinds.append('T'); continue
        if B is None:
            cE = k0(E); d = qsub(E, qcst(cE)); G = qsub(E, T.S0q(Q)); cD = k0(G)
            if not (cok(d) and 2 * abs(cE[1]) + 3 * qsup(d) < cE[0]): return 'fail', 'rotations', info
            B = dict(Eh=cE[0] + T.jRe(d), Dh=max(0, cD[0] + T.jRe(qsub(G, qcst(cD)))))
        cand = []
        for fr in ('plain', 'mirror'):
            for big in (0, 1):
                p = dict(big=big, y=y); p1 = (M.PrM if fr == 'mirror' else H.Pr)(Q, P6, z0, z1, x0, x1, p); f, C = M.factor(p1)
                if f is not None and f < .95: cand.append((f, fr, big, p1, p, C))
        if not cand: info['open'] = len(op); info['m1'] = min(o[0] for o in op); return 'fail', 'matrix', info
        cand.sort(key=lambda w: w[0]); f, fr, big, p1, p, C = cand[0]; p1.mat(C, 0); p.update(C=C, nc=0, ts=[[qsup(v) for v in q] for q in p1.T], mir=(fr == 'mirror'))
        for m, O in op:
            got = None; w = None
            for a_, b_ in O[:2]:
                w = M.code_searchX(p1, B['Eh'], B['Dh'], a_, b_, its)
                if w[0] is not None: got = w; break
            if got is None: info['open'] = len(op); info['m1'] = m; info['code'] = O[0]; return 'fail', 'code ' + str(w[5])[:150], info
            n = 'TH3'[got[0]]; info['n'][n] = info['n'].get(n, 0) + 1; info['worst'][n] = min(info['worst'].get(n, 9e9), got[4])
        kinds.append('M')
    if not kinds: return 'fail', 'no pairing', info
    return 'ok', ''.join(kinds), info
_tb = {}
def get(ID):
    if ID not in _tb:
        for l in open(TAB):
            d = json.loads(l)
            if d['id'] == ID: _tb[ID] = (Dz.Tube(d), F.FT(d)); break
    return _tb[ID]
TAB = os.environ.get('TAB', 'tubes.jsonl')
def var(ft, t, w, sg):
    """variation of the angles of the critical codes along the three axes (floating point), for the choice of the cut"""
    def an(tt):
        m, u, Dv, ww = ft.state(tt, sg=sg if sg else 1, w=None if sg else 0.); fr = F.frames(m, u, 1e-2)
        if not fr: return None
        return F.t1(m, fr[0][1])
    v = []
    for k in range(3):
        d = []
        for s_ in (1, -1):
            tt = list(t); tt[k] += s_ * w[k]; m, u, Dv, ww = ft.state(tt, sg=sg if sg else 1, w=None if sg else 0.); d.append(u + [Dv * 3])
        v.append(max(abs(a - b) for a, b in zip(*d)))
    return v
def node(job):
    ID, A, W, sg, seed = job; tb, ft = get(ID); t0 = time.time(); t = [a / S for a in A]; w = [a / S for a in W]
    Dv = tb.dval(t); res = []
    try:
        tv = tb.tv(A, W); yD = tb.y(19, tv)
        if sg is None:
            # both zeros: separate them if D stays away from 0, else a disc
            sd = cmath.sqrt(Dv)
            if abs(sd) > 1e-9:
                q = qrsq(yD, dy(1 / sd))
                if cok(q) and qsup(yD) < 1.6 * abs(cx(yD)) * S: return dict(job=job, st='split2', sec=time.time() - t0, ch=[(ID, A, W, 1, None), (ID, A, W, -1, None)])
            R = math.isqrt(qsup(yD) * S) + 2; Dm = tb.models(A, W, ('disc', R)); mode = ('disc', R)
        else:
            r = sg * cmath.sqrt(Dv); mode = ('root', dy(1 / r)); Dm = tb.models(A, W, mode)
        st, why, info = 'fail', '', {}
        st, why, info = pack2(Dm, 0)
    except Exception as ex: st, why, info = 'fail', 'EXC %s %s' % (type(ex).__name__, str(ex)[:80]), {}
    if st == 'ok': return dict(job=job, st='ok', kind=why, mode=mode, info=dict(n=info['n'], worst=info['worst']), sec=time.time() - t0)
    v = var(ft, t, w, sg); k = max(range(3), key=lambda i: v[i]); W2 = list(W); W2[k] = W[k] // 2; ch = []
    for s_ in (1, -1): A2 = list(A); A2[k] = A[k] + s_ * W2[k]; ch.append((ID, tuple(A2), tuple(W2), sg, None))
    return dict(job=job, st='cut', ax=k, why=why, sec=time.time() - t0, ch=ch, sg=sg, w=w)
if __name__ == '__main__':
    ID, out, lanes, secs = sys.argv[1], sys.argv[2], int(sys.argv[3]), float(sys.argv[4]); minw = float(sys.argv[5]) if len(sys.argv) > 5 else 1 / 256; T0 = time.time(); fo = open(out, 'w'); cnt = dict(ok=0, cut=0, split2=0, small=0); vol = 0.; kinds = {}; whys = {}
    H1 = S // 2; todo = [(ID, tuple(a), (H1,) * 3, None, None) for a in ((s0 * H1, s1 * H1, s2 * H1) for s0 in (1, -1) for s1 in (1, -1) for s2 in (1, -1))]; cpu = 0.
    with mp.Pool(lanes) as P:
        pend = [P.apply_async(node, (j,)) for j in todo]
        while pend and time.time() - T0 < secs:
            nx = []
            for p in pend:
                if not p.ready(): nx.append(p); continue
                r = p.get(); cnt[r['st']] = cnt.get(r['st'], 0) + 1; cpu += r['sec']; j = r['job']; f = 1
                for x in j[2]: f *= x / S
                if r['st'] == 'ok': vol += f * (1 if j[3] is None else .5); kinds[r['kind']] = kinds.get(r['kind'], 0) + 1; fo.write(json.dumps(r) + '\n'); fo.flush()
                elif r['st'] == 'cut' and max(r['ch'][0][2]) / S < minw: cnt['small'] += 1; fo.write(json.dumps(dict(r, st='small')) + '\n')
                else:
                    if r['st'] == 'cut': whys[r['why'].split(' ')[0]] = whys.get(r['why'].split(' ')[0], 0) + 1; fo.write(json.dumps(dict(st='cut', why=r['why'], w=r['w'], sg=r['sg'], A=j[1])) + '\n')
                    nx += [P.apply_async(node, (c,)) for c in r['ch']]
            pend = nx; time.sleep(.3)
        print(ID, 'END' if not pend else 'TIME', 'leaves', cnt['ok'], cnt, 'volume done %.4f' % (vol / 1.0), 'kinds', kinds, 'reasons', whys, 'open jobs', len(pend), 'cpu %.0f s wall %.0f s' % (cpu, time.time() - T0), flush=True); P.terminate()
