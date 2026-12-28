import sys, os, re, time; sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0); sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
import multiprocessing as mp
import ea_gen_v10f as X, ea_coll_v1 as EC
LF, SR, OD, NM, NP, MX = sys.argv[1:5] + [int(x) for x in sys.argv[5:7]]; W = {}
for l in list(open(LF))[1:]:
    f = l.rstrip('\n').split('\t'); W.setdefault(f[3], {})[f[0]] = tuple('AB'.index(s) for s in f[2])
def names(m):

    p = m.split('.')[1:]; return '/'.join(m.split('.')), '_'.join(p), {'TCP': 'TCL.' + '.'.join(p), 'R0Coll': 'EKSL.Ev.COLL.' + '.'.join(p), 'R0O': 'EKSL.Ev.COLL.' + m}.get(m.split('.')[0], 'EKSL.Ev.' + '.'.join(p))
CH = int(os.environ.get('CHUNK', '4'))
def job(j):
    m, ci, Wm = j; W = {m: Wm}; t0 = time.time(); src, short, ev = names(m); short += '' if ci is None else '_c%d' % ci; out, rows, bad = [], [], []; x = '%s/%s.lean' % (SR, src)
    try: TS = [T for T in EC.tubes([x]) if T.name in W[m]]
    except Exception as e: return m, rows, [(t, s, '?', 'READ %r' % (e,), 0) for t, v in W[m].items() for s in v], time.time() - t0
    miss = set(W[m]) - {T.name for T in TS}; bad += [(t, s, '?', 'NOT IN SOURCE', 0) for t in miss for s in W[m][t]]
    MODS = []; cur = None
    def flush():
        nonlocal cur
        if cur and cur['out']:
            nm = short if not MODS and cur['last'] else '%s_%d' % (short, len(MODS)); mod = 'CB2MS.%s.%s' % (NM, nm); MODS.append(mod); im = ['EKSL.CE.ChartR0CollMix%dV1' % k for k in sorted(cur['ks'])] + ['CB2M.HomLeafV5'] + cur['imp']
            open('%s/CB2MS/%s/%s.lean' % (OD, NM, nm), 'w').write('\n'.join(['import %s' % a for a in [ev] + list(dict.fromkeys(im))] + [''] + X.HDR + ['/-! # %s (coneBoth2 py/ea_cbatch_v10.py, 2026-12-23; input 3 hRestAll): collapse sides of %s, both end equations, EVERY end mass `T`. Standard axioms only. -/' % (mod, m), ''] + cur['pre'] + cur['out'] + ['#print axioms %s' % r[4] for r in cur['rows']] + ['']))
            rows.extend([tuple(mod if k == 3 else v for k, v in enumerate(r)) for r in cur['rows']])
        cur = dict(out=[], pre=[], imp=[], ks=set(), rows=[], cost=0., last=False)
    flush()
    for T in TS:
        k = {'mix1': 1, 'mix2': 2, 'mix3': 3}[T.cls]; ns = 'CB2MS.%s.%s' % (NM, T.name)
        try: i, im, pre, L = X.tube_text(T, '%s.%s.td' % (ev, T.name), 'EKSL.CE.ChartR0CollMix%dV1.collOK' % k, ns, MX, W[m][T.name])
        except Exception as e: bad += [(T.name, s, T.cls, 'ERROR %r' % (e,), 0) for s in W[m][T.name]]; continue
        nc = i.get('cones', 0); c = 1. + 1.0 * (i['pieces'] - nc) + 6. * nc + 13. * i.get('refs', 0)
        if cur['out'] and cur['cost'] + c > 150.: flush()
        for s in W[m][T.name]:
            if s in i['closed']: cur['rows'].append((T.name, 'AB'[s], T.cls, '', '%s.side%s' % (ns, 'AB'[s]), '%d/%d/%d' % (i['pieces'], i.get('refs', 0), nc), '%.2f' % i['win'], '%.1f' % i['secs'], i.get('oth')))
            else: bad.append((T.name, s, T.cls, i['why'].get(s), i['secs']))
        if L: cur['ks'].add(k); cur['out'] += L; cur['pre'] += pre; cur['imp'] += im; cur['cost'] += c
    cur['last'] = True; flush()
    return m, rows, bad, time.time() - t0
if __name__ == '__main__':
    os.makedirs('%s/CB2MS/%s' % (OD, NM), exist_ok=True); XD = OD + '/../../ord'; fi, fo = open('%s/CIDX_%s.tsv' % (XD, NM), 'w'), open('%s/COPEN_%s.tsv' % (XD, NM), 'w'); fi.write('tube\tside\tclass\tmodule\ttheorem\tpieces_of_the_tube\twindow\tsecs\tother_combinations\n'); fo.write('tube\tside\tclass\twhy\tsecs\n'); fi.flush(); n = [0, 0]; t0 = time.time(); cpu = 0.
    JOBS = [(m, None if len(W[m]) <= CH else i // CH, dict(list(W[m].items())[i:i + CH])) for m in W for i in range(0, len(W[m]), CH)]
    with mp.get_context('fork').Pool(NP) as p:
        for m, rows, bad, s in p.imap_unordered(job, JOBS, chunksize=1):
            cpu += s; n[0] += len(rows); n[1] += len(bad); fi.write(''.join('\t'.join(map(str, r)) + '\n' for r in rows)); fi.flush(); fo.write(''.join('\t'.join((str(b[0]), 'AB'[b[1]], str(b[2]), str(b[3]), '%.0f' % b[4])) + '\n' for b in bad)); fo.flush()
    print('LIST %s: %d modules, sides closed %d open %d, %.0f processor-seconds, %.0f s' % (NM, len(W), *n, cpu, time.time() - t0))
