import sys
_TA = sys.argv[1:]; sys.argv = ['x']
exec(compile(open(__import__('near_home').TWIN + 'ns_prod_v1.py').read(), 'ns_prod_v1', 'exec'))
AA = _TA; N.ORDER[:] = ORD[-1]

GUARD, GUARDZ = float(os.environ.get('GUARD', '128')), float(os.environ.get('GUARDZ', '4096'))
def widths(P): return [float(P[3]), float(P[4]), float(P[5]) / max(float(1 + P[2]), float(P[5]))]
DIRC = os.environ.get('DIRC', '1') == '1'
def best_cut(P, op, side, par=()):
    r, w = widths(P), [float(x) for x in P[3:]]
    axes = [a for a in range(3) if not GUARD or r[a] * (GUARD if a == 2 else GUARDZ) >= max(w[b] for b in range(3) if b != a)] or [0, 1, 2]
    kids = {ax: [(Q, [close(Q, side, bool(m)) for m in op]) for Q in (half(P, ax, -1), half(P, ax, 1))] for ax in axes}
    ncl = {a: sum(x[0] for _, c in k for x in c) for a, k in kids.items()}; tot = {a: sum(x[2] for _, c in k for x in c) for a, k in kids.items()}; mx = max(ncl.values()); cand = [a for a in axes if ncl[a] == mx]
    dr = [x[3] for x in par if len(x) > 3 and x[3]] if DIRC else []
    if mx == 0 and min(x[2] for k in kids.values() for _, c in k for x in c) >= 20: d = dsp(P); ax = max(axes, key=lambda a: d[a])
    elif dr and len(cand) > 1: ax = max(cand, key=lambda a: sum(v[a] for v in dr))
    else: ax = min(cand, key=lambda a: (tot[a], a))
    return (tot[ax], ax), ax, kids[ax]

FA = {'__file__': __import__('near_home').TWIN + 'ns_fast_v2.py', '__name__': 'fast'}; exec(compile(open(FA['__file__']).read(), 'ns_fast_v2', 'exec'), FA); FA['install2'](NS)

if __name__ == '__main__':
    tube, side, outf, D, np_ = AA[0], AA[1], AA[2], int(AA[3]), int(AA[4]); root = tuple(Fr(x) for x in (0, 0, 0, 1, 1, 1)); t0 = time.time(); lv = opn = ev = 0; vo = 0.0; tot = collections.Counter()
    with Pool(np_, init, (tube,)) as pool, open(outf, 'w') as f:
        pend = collections.deque([pool.apply_async(work2, (('', root, (None, None), side, D, None),))])
        while pend:
            r = pend.popleft()
            if not r.ready():
                r.wait(.01)
                if not r.ready(): pend.append(r); continue
            rec, ch = r.get(); ev += 1; f.write(json.dumps(rec) + '\n')
            if not ch:
                lv += 1; v = float(Fr(rec['P'][3]) * Fr(rec['P'][4]) * Fr(rec['P'][5]))
                if not rec['ok']: opn += 1; vo += v
                tot[' / '.join((x or 'open').split(' ')[0] for x in rec['how'])] += 1
            pend.extend(pool.apply_async(work2, (j,)) for j in ch)
            if ev % 200 == 0: f.flush(); print('nodes', ev, 'leaves', lv, 'open', opn, 'pending', len(pend), 'sec %.0f' % (time.time() - t0), flush=True)
    print('DONE nodes', ev, 'leaves', lv, 'open', opn, 'share of volume open %.2e' % vo, 'sec %.0f' % (time.time() - t0)); print(tot.most_common(12))
