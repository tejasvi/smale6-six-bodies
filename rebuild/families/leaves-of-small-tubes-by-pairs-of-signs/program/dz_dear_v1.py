#!/usr/bin/env python3
"""dz_dear_v1.py IN.jsonl OUT LANES [DEPTH]: the pack 'T1 pair by pair without matrix, else H / T3 with one matrix' on tube certificates (whole tube, then halves down to DEPTH), with the least T1 angle at the centre"""
import sys, os, json, math, cmath, time, importlib.util, multiprocessing as mp
sys.dont_write_bytecode = True; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.set_int_max_str_digits(0)
import dz_cover_v1 as C, dz_float_v1 as F
Dz, T, H, S = C.Dz, C.T, C.H, C.S
sp = importlib.util.spec_from_file_location('t3orig', HERE + '/t3_twin_v8.py'); T0 = importlib.util.module_from_spec(sp); sp.loader.exec_module(T0)
def fix(c):
    e = dict(c)
    for k, v in c.items():
        if isinstance(v, list): e[k] = [int(x) for x in v]
    return e
def sub(c, s, w):
    """the piece of the tube: xA' = xA + s xB, xB' = w xB is NOT enough (the polynomials are in t): use the models over the piece"""
    raise NotImplementedError
def ang(Dm):
    m3 = [Dz.cx(v) for v in Dm['rho']]; m = [1.0 / m3[2].real, m3[0].real / m3[2].real, m3[1].real / m3[2].real, 1.0]; u = [Dz.cx(v) for v in Dm['u']]; fr = F.frames(m, u, 1e-2); return min((F.t1(m, f[1])[0] for f in fr), default=(9, 0, 0, 0))
def run(l):
    d = json.loads(l); c = fix(d['cert']); t0 = time.time(); r = dict(zero=d['zero'], node=d['node'], leaf=d['leaf'], cells=d['cells'])
    try: Dm = T0.tubeM(c)
    except Exception as ex: r.update(st='EXC ' + str(ex)[:80]); return r
    a = ang(Dm); r['ang'] = round(a[0], 4); r['codes'] = a[1:]; best = None
    for rot in (0, 1, 2):
        try: st, why, info = C.pack2(Dm, rot)
        except Exception as ex: st, why, info = 'fail', 'EXC %s %s' % (type(ex).__name__, str(ex)[:60]), {}
        if st == 'ok': best = (rot, st, why, info); break
        if best is None or ('rot' not in why and 'rot' in best[2]): best = (rot, st, why, info)
    r.update(rot=best[0], st=best[1], why=best[2], n=best[3].get('n'), worst={k: round(v, 2) for k, v in (best[3].get('worst') or {}).items()}, m1=best[3].get('m1'), open=best[3].get('open'), sec=round(time.time() - t0, 1)); return r
if __name__ == '__main__':
    L = [l for l in open(sys.argv[1]) if l.strip()]; out = open(sys.argv[2], 'w'); import collections; n = collections.defaultdict(collections.Counter); cells = collections.Counter(); tot = collections.Counter()
    with mp.Pool(int(sys.argv[3])) as P:
        for r in P.imap_unordered(run, L):
            out.write(json.dumps(r) + '\n'); out.flush(); k = 'ok ' + ('T' if r['st'] == 'ok' and set(r['why']) == {'T'} else 'M') if r['st'] == 'ok' else 'NO ' + (r.get('why') or r['st']).split(' ')[0]; n[r['zero']][k] += 1; tot[r['zero']] += r['cells']; cells[r['zero']] += r['cells'] * (r['st'] == 'ok')
    for z in sorted(n): print(z, dict(n[z]), 'cells closed %d of %d' % (cells[z], tot[z]))
