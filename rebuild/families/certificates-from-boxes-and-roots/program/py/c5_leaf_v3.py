pass
import json, os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from multiprocessing import Pool
import numpy as np
import pkchart_v4 as C, charts_c5_gen_v1 as CG, leaf_gen_v4 as LG, c5_rec_v3 as RC, c5_cell_v9 as CE, c5_start_v1 as S
COL = 'family sector chart group row tag sub class_remark record_namespace module olean_sha16 build_ok box_spec[x0;x1;v] zeros_point[x0,x1,v] zeros_point_kind zero[X_re,X_im,Y_re,Y_im,C12_re,C12_im,C13_re,C13_im,C23_re,C23_im] CS(2^96) HS(2^96) D box facts_module facts_olean_sha16 data_module data_olean_sha16'.split()

def solve1(a):
    name, sec, lab, p, h, z, xu = a; C.LN.set_sc(96); ch = S.chart(name, sec, CE.ST); p, h = np.array(p), np.array(h); z, _ = ch.KJ.zero(p, np.array([complex(*q) for q in z])); xu, _ = ch.KU.zero(p, np.array([complex(*q) for q in xu])); r, why, _ = C.solve(ch, p, h, z, xu)
    return r, why, [[v.real, v.imag] for v in z]

def spec(p, h):
    out = []
    for a, b in zip(p, h):
        lo, hi = Fr(a) - Fr(b), Fr(a) + Fr(b); d = max(lo.denominator, hi.denominator); e = d.bit_length() - 1; assert 1 << e == d; out.append('%d,%d,%d' % (lo * d, hi * d, e))
    return ';'.join(out)

def main():
    d = json.load(open(sys.argv[1])); out = sys.argv[2]; np_ = int(sys.argv[3]) if len(sys.argv) > 3 else 6; t0 = time.time(); cell, sec = d['cell'], d['sec']; kk = '%02d' % sec; jobs, idx = [], []
    for n, nd in enumerate(d['nodes']):
        p, h = [float(Fr(v)) for v in nd['p']], [float(Fr(v)) for v in nd['h']]; xu = nd['zeros'][0]['zero'][:2]; jobs += [(z['chart'], sec, z['label'], p, h, z['zero'], xu) for z in nd['zeros']]; idx += [n] * len(nd['zeros'])
    with Pool(np_) as P: R = P.map(solve1, jobs, chunksize=1)
    bad = [(j[2], r[1]) for j, r in zip(jobs, R) if r[0] is None]; print('solved %d, open %d, %.0f s' % (len(R), len(bad), time.time() - t0), bad[:5], flush=True)
    rows, mods, leaves, fimp, flines = [], [], [], [], []; C.LN.set_sc(96)
    for n, nd, t2 in [(n, nd, t2) for n, nd in enumerate(d['nodes']) for t2 in (False, True)]:
        rr = [(j, r) for i, j, r in zip(idx, jobs, R) if i == n and r[0] is not None and (j[0] == 'T2') == t2]
        if not rr: continue
        fam = nd['fam']; tag = 'C%s%s%s%s' % (cell, fam[0], nd['path'] or 'W', 'T' if t2 else ''); mod = 'PKU5.' + tag; recs = []
        for (name, _, lab, _, _, _, _), (res, _, z) in rr:
            ch = S.chart(name, sec, CE.ST); U, J, V = CG.names(name, sec); recs.append(dict(res=res, ch=ch, J=J, V=V, label=lab, ex=ch.exs[res['iv']], mF=6))
        assert len({json.dumps(r['res']['U']['cen_st']) for r in recs}) == 1; e = recs[0]['ex']
        im, ln = LG.leaf(out, mod, recs[0]['ch'], recs, e['kinds'], U, 'cell %s (%s), chart %s, box %s' % (cell, d['name'], fam, nd['path'] or 'whole'), kmod=e['kmod'], split=True, ktn='KT2' if t2 else 'KT'); fimp += [m for m in im if m not in fimp]; flines += ln; lv = []
        for r in recs:
            a = {x[1][1]: x[2] for x in r['res']['atoms'] if x[0] == 'ge'}
            if t2: lv.append((r['label'], 'T2', a, 1 if [x for x in r['res']['atoms'] if x[0] == 'imNe'][0][1][0] == 'mul' else -1))
            else: lv.append((r['label'], r['ch'].exs[0]['var'], [a[i] for i in range(len(r['ex']['KO']))]))
        leaves.append((mod, tag, 'T2' if t2 else fam, lv)); mods.append(mod); cs, hs = recs[0]['res']['cs'], recs[0]['res']['hs']
        for i, (r, (j, q)) in enumerate(zip(recs, rr), 1):
            rows.append(['C5P', kk, fam, 'Q' + cell, str(i), tag, '-', r['label'], RC.ns(fam, tag, i), 'PKU5.C%sRec' % cell, '@', '@', spec(nd['p'], nd['h']), ','.join('%.12g' % v for v in j[3]), 'centre', ','.join('%.12g' % v for w in q[2][2:7] for v in w), ','.join(map(str, cs)), ','.join(map(str, hs)), '6', '@', 'PKU5.C%sRec' % cell, '@', mod, '@'])
    RC.rec(out, 'PKU5.C%sRec' % cell, kk, leaves, (fimp, flines))
    with open(os.path.join(out, 'C%s_ROWS.tsv' % cell), 'w') as f: f.write('\n'.join('\t'.join(r) for r in [COL] + rows) + '\n')
    open(os.path.join(out, 'C%s_MODS.txt' % cell), 'w').write('\n'.join(mods) + '\n'); print('cell %s: leaves %d records %d, %.0f s' % (cell, len(mods), len(rows), time.time() - t0))

if __name__ == '__main__': main()
