import sys, os, re, time; sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0); sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
import multiprocessing as mp
import ea_cebx_v3 as X, ea_coll_v1 as EC
LF, SR, OD, NM, NP, MX = sys.argv[1:5] + [int(x) for x in sys.argv[5:7]]; W = {}
for l in list(open(LF))[1:]:
    f = l.rstrip('\n').split('\t'); W.setdefault(f[3], {})[f[0]] = tuple('AB'.index(s) for s in f[2])
def names(m):

    p = m.split('.')[1:]; return '/'.join(m.split('.')), '_'.join(p), {'R0Coll': 'EKSL.Ev.COLL.' + '.'.join(p), 'R0O': 'EKSL.Ev.COLL.' + m}.get(m.split('.')[0], 'EKSL.Ev.' + '.'.join(p))
def job(m):
    t0 = time.time(); src, short, ev = names(m); out, rows, bad = [], [], []; ks = set(); x = '%s/%s.lean' % (SR, src)
    try: TS = [T for T in EC.tubes([x]) if T.name in W[m]]
    except Exception as e: return m, rows, [(t, s, '?', 'READ %r' % (e,), 0) for t, v in W[m].items() for s in v], time.time() - t0
    miss = set(W[m]) - {T.name for T in TS}; bad += [(t, s, '?', 'NOT IN SOURCE', 0) for t in miss for s in W[m][t]]
    for T in TS:
        k = {'mix1': 1, 'mix2': 2, 'mix3': 3}[T.cls]; ns = 'CB2MS.%s.%s' % (NM, T.name)
        try: i, L = X.tube_text(T, '%s.%s.td' % (ev, T.name), 'EKSL.CE.ChartR0CollMix%dV1.collOK' % k, ns, MX, W[m][T.name])
        except Exception as e: bad += [(T.name, s, T.cls, 'ERROR %r' % (e,), 0) for s in W[m][T.name]]; continue
        for s in W[m][T.name]:
            if s in i['closed']: rows.append((T.name, 'AB'[s], T.cls, 'CB2MS.%s.%s' % (NM, short), '%s.side%s' % (ns, 'AB'[s]), i['pieces'], '%.2f' % i['win'], '%.1f' % i['secs'], i.get('oth')))
            else: bad.append((T.name, s, T.cls, i['why'].get(s), i['secs']))
        if L: ks.add(k); out += L
    if out: open('%s/CB2MS/%s/%s.lean' % (OD, NM, short), 'w').write('\n'.join(['import %s' % ev] + ['import EKSL.CE.ChartR0CollMix%dV1' % k for k in sorted(ks)] + ['import CB2M.SideOV1', ''] + X.HDR + ['/-! # CB2MS.%s.%s (coneBoth2 py/ea_cbatch_v1.py, 2026-12-23; input 3 hRestAll): collapse sides of %s, both end equations, EVERY end mass `T`. Standard axioms only. -/' % (NM, short, m), ''] + out + ['#print axioms %s' % r[4] for r in rows] + ['']))
    return m, rows, bad, time.time() - t0
if __name__ == '__main__':
    os.makedirs('%s/CB2MS/%s' % (OD, NM), exist_ok=True); XD = OD + '/../../ord'; fi, fo = open('%s/CIDX_%s.tsv' % (XD, NM), 'w'), open('%s/COPEN_%s.tsv' % (XD, NM), 'w'); fi.write('tube\tside\tclass\tmodule\ttheorem\tpieces_of_the_tube\twindow\tsecs\tother_combinations\n'); fo.write('tube\tside\tclass\twhy\tsecs\n'); fi.flush(); n = [0, 0]; t0 = time.time(); cpu = 0.
    with mp.get_context('fork').Pool(NP) as p:
        for m, rows, bad, s in p.imap_unordered(job, list(W), chunksize=1):
            cpu += s; n[0] += len(rows); n[1] += len(bad); fi.write(''.join('\t'.join(map(str, r)) + '\n' for r in rows)); fi.flush(); fo.write(''.join('\t'.join((str(b[0]), 'AB'[b[1]], str(b[2]), str(b[3]), '%.0f' % b[4])) + '\n' for b in bad)); fo.flush()
    print('LIST %s: %d modules, sides closed %d open %d, %.0f processor-seconds, %.0f s' % (NM, len(W), *n, cpu, time.time() - t0))
