
0
import sys, os, json, time, importlib.util, multiprocessing as mp
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
sp = importlib.util.spec_from_file_location('kt3', os.path.join(HERE, 'corner_kt_v3.py')); KT = importlib.util.module_from_spec(sp); sp.loader.exec_module(KT)
XG, MQ, madd, msub, mmul, minv, mneg, mint, mono, mok = KT.XG, KT.MQ, KT.madd, KT.msub, KT.mmul, KT.minv, KT.mneg, KT.mint, KT.mono, KT.mok
def evPh(box, p):
    (c0, h0), (c1, h1), (c2, h2) = box
    return KT.EV((KT.l30(c0, h0, p[0], p[3]), KT.l30(c1, h1, p[1], p[4]), 2 ** 30), (KT.h30(c0, h0, p[0], p[3]), KT.h30(c1, h1, p[1], p[4]), 2 ** 30),
                 KT.qaP(c0, h0, p), KT.cdP(c1, h1, p), XG.gint(1), XG.gint(1))
def r5_piece(box, polys, rin, chart, sd, cls, p):
    E = evPh(box, p)
    X = [KT.PF.pieceB(XG, 0, 0, 0, polys[j][0], polys[j][1], rin[j], rin[6 + j], tuple(p)) for j in range(6)]
    r = KT.CHARTS[chart](E, X)
    if r is None: return None, 'ownOK'
    O, U, Cd = r
    one = mint(1); td = MQ((0, 0, 0), KT.tdP(box[2][0], box[2][1], p))
    if chart.startswith('ChartSNCmx2') or chart.startswith('ChartSNCmx3'):
        td = KT.mneg(td)
    it = mmul(KT.IQ, td); sq = lambda x: mmul(x, x); cb = lambda x: mmul(mmul(x, x), x); sg = (lambda x: mneg(x)) if sd else (lambda x: x)
    Pl, Mi = madd(E, one, it), msub(E, one, it)
    if cls == 'mix2': P2 = madd(E, mmul(Pl, mmul(U, O[0])), Mi); Cq = mmul(Cd, Mi)
    elif cls == 'mix1': P2 = madd(E, mmul(Mi, mmul(U, O[0])), Pl); Cq = mmul(Cd, Mi)
    else: P2 = mmul(madd(E, mmul(U, O[0]), one), Mi); Cq = mmul(Cd, Pl)
    if not (mok(O[0]) and mok(O[1]) and mok(Cq)): return None, 'ok y0/y1/Cq'
    RR = mmul(mmul(P2, minv(Cq)), mmul(P2, minv(Cq)))
    if not mok(RR): return None, 'ok RR'
    X2 = mmul(O[0], O[0]); X3 = mmul(X2, minv(RR)); D25 = minv(O[1]); D35 = mmul(O[2], minv(O[1]))
    D12 = sg(mmul(O[3], minv(O[1]))); D13 = sg(mmul(O[5], minv(O[1]))); D23 = sg(mmul(O[4], minv(O[1])))
    FA = msub(E, one, mmul(X2, sq(D25))); FB = msub(E, one, mmul(X3, sq(D35))); FAB = msub(E, mmul(X2, sq(D25)), mmul(X3, sq(D35))); Dd = msub(E, cb(D25), cb(D35))
    for nm, F in (('FA', FA), ('FB', FB), ('FAB', FAB), ('Dd', Dd)):
        if not mok(F): return None, 'ok ' + nm
    T1A = mneg(mmul(mmul(D12, sq(D25)), minv(FA))); T1B = mneg(mmul(mmul(D13, sq(D35)), minv(FB))); TAB = mneg(mmul(mmul(D23, mmul(sq(D25), sq(D35))), minv(FAB)))
    R5 = mmul(madd(E, msub(E, T1A, T1B), TAB), minv(Dd))
    (rl, rh), (il, ih) = XG.rect_q(R5.g)
    if il > 0 or ih < 0 or rh < 0: return True, ''
    return None, 'phase (%.2g..%.2g, %.2g..%.2g)' % (float(rl), float(rh), float(il), float(ih))
def section(path, cell):
    src = open(path).read(); a = src.find('namespace PK2.%s\n' % cell); b = src.rfind('end PK2.%s\n' % cell)
    return None if a < 0 or b < 0 else src[a:b + len('end PK2.%s\n' % cell)]
def half(p, ax, s):
    m, h = list(p[:3]), list(p[3:]); m[ax] = m[ax] + h[ax] / 2 * s; h[ax] = h[ax] / 2; return tuple(m + h)
def job(arg):
    l, DMAX = arg
    z = l.split(); cell, side, chart, path = z[0], z[1], z[2], z[4]; cls = z[6] if len(z) > 6 else 'mix2'
    t0 = time.time()
    try:
        sec = section(path, cell)
        if sec is None: return dict(cell=cell, side=side, error='no section')
        if chart == '?':
            import re as _re
            m = _re.search(r'open PK2\.(ChartSNC\w+)', sec); chart = m.group(1) if m else '?'
        if chart not in KT.CHARTS: return dict(cell=cell, side=side, chart=chart, error='no chart program')
        polys, rin, box = XG.parse(sec)
        st = dict(leaves=0, open=0, why={}, vol_open=Fr(0))
        def solve(p, d):
            ok, why = r5_piece(box, polys, rin, chart, side == 'B', cls, p)
            if ok: st['leaves'] += 1; return
            if d >= DMAX: st['open'] += 1; st['why'][why[:12]] = st['why'].get(why[:12], 0) + 1; st['vol_open'] += p[3] * p[4] * p[5]; return
            ax = max(range(3), key=lambda i: p[3 + i])
            solve(half(p, ax, -1), d + 1); solve(half(p, ax, 1), d + 1)
        solve((Fr(0), Fr(0), Fr(0), Fr(1), Fr(1), Fr(1)), 0)
        return dict(cell=cell, side=side, chart=chart, cls=cls, sector=z[5] if len(z) > 5 else '', leaves=st['leaves'], open=st['open'], vol_open=float(st['vol_open']), why=st['why'], sec_s=round(time.time() - t0, 1))
    except Exception as e:
        return dict(cell=cell, side=side, error=repr(e)[:200])
def main():
    lst, outd, NP = sys.argv[1], sys.argv[2], int(sys.argv[3]); DMAX = int(sys.argv[4]) if len(sys.argv) > 4 else 6
    os.makedirs(outd, exist_ok=True)
    L = [l for l in open(lst) if l.strip()]
    with mp.get_context('fork').Pool(NP) as pool, open(os.path.join(outd, 'summary.jsonl'), 'a') as out:
        for r in pool.imap_unordered(job, [(l, DMAX) for l in L]):
            out.write(json.dumps(r) + '\n'); out.flush()
if __name__ == '__main__':
    main()
