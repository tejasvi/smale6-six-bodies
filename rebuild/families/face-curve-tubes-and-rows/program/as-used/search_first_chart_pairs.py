# tubes pk_cover_v9.py (= v6 + env SPART=k/n: only this part of the sig range)
# tubes pk_cover_v6.py (= v1 on pk_lib_v6.py: start from the seeds of the call): cover of a region round a meeting curve by PAIR boxes in the moved frame (X1 = vc(sig) + v'), one degree choice, float test first, exact twin on request.
# v5: mode int = certificate integers without the exact twin (Lean decides); boxes that fail are listed as open; NMAX nodes.
# usage: CALL.sh OUTD REGION CFG FM TLIM OUT.json [exact|int] [NMAX]      REGION = 'whole' or w:RA,RB (|a| <= RA, |b| <= RB over the whole sig range) or s0,s1,a0,a1,b0,b1
#   split axis = the one whose half helps the float ratio most (float_try of certificates's driver); boxes outside the crossed cells are dropped (its outside_cells).
# The machinery (frame, program, centre) is pk_lib_v6.py.
import sys, os, runpy, time, json
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
call, OUTD, REG, CF, FM, TL, OF = sys.argv[1:8]; MODE = sys.argv[8] if len(sys.argv) > 8 else ''; EX = MODE == 'exact'; RF = float(os.environ.get('RFAC', '1.3')); NMAX = int(sys.argv[9]) if len(sys.argv) > 9 else 10 ** 9; OPEN = []; FM, TL = float(FM), float(TL)
sys.argv = [HERE + '/pk_lib_v6.py', call, OUTD]
Q = runpy.run_path(HERE + '/pk_lib_v6.py')
import numpy as np  # noqa: E402
M, pr, G, move, shift, Zs, ps = (Q[k] for k in ('M', 'pr', 'G', 'move', 'shift', 'Zs', 'ps'))
cd, yd, gR, gM = (int(v) for v in CF.split('/')); G.update(cd=cd, yd=yd, gR=gR, gM=gM)
B0 = Q['B0'] if REG == 'whole' else ((Q['B0'][0],) + tuple((-Fr(r), Fr(r)) for r in REG[2:].split(','))) if REG.startswith('w:') else tuple((Fr(REG.split(',')[2 * i]), Fr(REG.split(',')[2 * i + 1])) for i in range(3))
if os.environ.get('SPART'):   # v9: part k of n of the sig range
    k_, n_ = (int(v) for v in os.environ['SPART'].split('/')); lo_, hi_ = Fr(B0[0][0]), Fr(B0[0][1]); cut = lambda i: lo_ if i == 0 else hi_ if i == n_ else Fr(round((lo_ + (hi_ - lo_) * i / n_) * 2 ** 20), 2 ** 20); B0 = ((cut(k_), cut(k_ + 1)),) + tuple(B0[1:])  # noqa: E731
T0 = time.time(); q0 = np.array(M['box_pc_h'](B0)[2]); Y0, o = move(M['K2'].eng, Zs, ps, q0); assert o
queue, res, st = [(B0, 0, '0', q0, Y0)], [], dict(box=0, node=0, out=0, lost=0, deep=0, exact_bad=0)
def width(Xs, Ys, pcI, hI, rf):
    """digits of 160 bits hold as long as |a|_1 |b|_1 < 2^30 for every product (guard of MixTMC6.cmulC at scale 2^64); else the kit with 192 bits.  One float evaluation with the products recorded"""
    ONE = M['ONE']; pcf, hf = [v / ONE for v in pcI], [v / ONE for v in hI]; big = [0.0]; e = pr.eng; HP = M['PE'].HP
    l1 = lambda t: float(np.abs(t.c.real).sum() + np.abs(t.c.imag).sum())  # noqa: E731

    def mul(a_, b_):
        big[0] = max(big[0], l1(a_) * l1(b_)); return a_.mul(b_, exact_hi=False)
    BR = HP.Basis(3, gR); F_ = e.rows.run(e.par_tms(BR, pcf, hf) + [x.trunc(BR) for x in Xs], lambda v: HP.TM.const(BR, v), mul); mF = max(l1(f) for f in F_); mY = max(l1(y) for row in Ys for y in row)
    BM = HP.Basis(3, gM); X_ = [x.trunc(BM) for x in Xs]; J_ = e.jac.run(e.par_tms(BM, pcf, hf) + [HP.TM(BM, x.c, x.e + r_) for x, r_ in zip(X_, rf)], lambda v: HP.TM.const(BM, v), mul); mJ = max(l1(j) for j in J_)
    return 160 if max(big[0], mY * mF, mY * mJ) < 2.0 ** 28.5 else 192


def to_int(dat):
    pcI, hI, Xs, Ys, rf = dat; ONE = M['ONE']; ti = lambda v: int(round(v * ONE))  # noqa: E731   (as exact_try of a2fc_cf_group_v6.py)
    k = dict(pc=pcI, h=hI, gR=gR, gM=gM, c_deg=cd, ydeg=yd, X=[([ti(q.real) for q in x.c], [ti(q.imag) for q in x.c]) for x in Xs], Y=[[([ti(q.real) for q in y.c], [ti(q.imag) for q in y.c]) for y in row] for row in Ys])
    k['rR'] = [max(1, int(np.ceil(v * ONE * RF))) for v in rf]; k['rI'] = list(k['rR']); k['twinW'] = width(Xs, Ys, pcI, hI, rf); return k


qs = lambda b: [[str(a_), str(b_)] for a_, b_ in b]  # noqa: E731
while queue and time.time() - T0 < TL and st['node'] < NMAX:
    box, dep, path, p, Yk = queue.pop(0)
    if M['outside_cells'](box):
        st['out'] += 1; continue
    st['node'] += 1; pcf = np.array(M['box_pc_h'](box)[2]); Y, o1 = move(M['K2'].eng, Yk, p, pcf); Z, o2 = M['newton'](pr.eng, shift(Y, pcf[0]), pcf)
    if not (o1 and o2):
        st['lost'] += 1; OPEN.append(['lost', qs(box)]); continue
    try:
        r = M['float_try'](pr, box, Z, FM, 0)
    except Exception:  # noqa: BLE001
        r = (False, float('inf'), None, None)
    good = bool(r[0])
    if good and EX:
        ok, cert, worst = M['exact_try'](pr, r[2]); good = ok
        if ok:
            res.append(dict(path=path, box_q=[[str(a), str(b)] for a, b in box], cfg=[cd, yd, gR, gM], ratio=float(r[1]), exact=float(worst), cert=cert))
        else:
            st['exact_bad'] += 1
    if good:
        st['box'] += 1
        if not EX:
            res.append(dict(path=path, box_q=qs(box), cfg=[cd, yd, gR, gM], ratio=float(r[1]), exact=float(r[1]), **(dict(cert=to_int(r[2])) if MODE in ('int', 'intchk') else {})))
            if MODE == 'intchk':
                k_ = res[-1]['cert']; t_ = time.time(); q_ = M['TW'].check(pr.ins, pr.out, 3, 11, k_, k_['twinW']); res[-1]['exact'] = float(q_[1]); print('CHK %s float %.3f exact %.3f %s (%.0f s) W %d' % (path, r[1], q_[1], q_[0], time.time() - t_, k_['twinW']), flush=True)
        continue
    if dep >= 12:
        st['deep'] += 1; OPEN.append(['deep', qs(box)]); continue
    kd = r[3][1] if r[3] else max(range(3), key=lambda d: float(box[d][1] - box[d][0]) / float(B0[d][1] - B0[d][0]))
    lo, hi = box[kd]; mid = (lo + hi) / 2
    for h, ab in enumerate(((lo, mid), (mid, hi))):
        bb = list(box); bb[kd] = ab; queue.append((tuple(bb), dep + 1, path + 'abcdef'[2 * kd + h], pcf, Y))
json.dump(dict(chart=Q['K2C'], rc=Q['SH']['rc'], uc=Q['SH']['uc'], vc=Q['vc'], prog_sha256=Q['PSHA'], call=call, cfg=CF, fm=FM, stat=st, left=len(queue), region=qs(B0), open=OPEN + [['left', qs(q[0])] for q in queue], certs=res), open(OF, 'x'))
print('COVER cfg %s fm %s exact %s: %s left %d, %.0f s' % (CF, FM, EX, st, len(queue), time.time() - T0), flush=True)
