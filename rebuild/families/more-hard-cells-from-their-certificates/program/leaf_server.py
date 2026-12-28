"""leaf_server.py HERE CHAIN: the scaled direction leaf (it needs modules of its own, so it runs as a process of its own); one JSON request a line {K5, W, lift, e, mode, t, d} -> {text, d}"""
import json, os, sys

HERE, G0 = sys.argv[1], sys.argv[2].rstrip('/') + '/'; IN = sys.stdin; sys.path.insert(0, HERE)
import fastfrac  # noqa: E402

fastfrac.install()
import portable  # noqa: E402
sys.path[:0] = [G0 + 'p02/suppB/sc', G0 + 'p05/pm']; os.environ['HL_NEW'] = '0'; sys.argv = ['x']
import sc_on  # noqa: F401,E402
import pm_leafserver_v2 as PL  # noqa: E402
assert PL.HL.PROG == 'dz_prog_sc_v1', PL.HL.PROG
sys.path.insert(0, G0 + 'p36/lightC/more')
import mixtm4_fast_v3 as MF_  # noqa: E402
MF_.install(); D = PL.D; portable.install(D); _box = PL._box


def box(K, e9):
    if portable.STATE['mode'] is None: return _box(K, e9)
    pc, h = [], []
    for i in range(3): v = portable.values(D.M125, D.poly(e9[i])[0]).real; lo, hi = float(v.min()), float(v.max()); pc.append((lo + hi) / 2); h.append(max((hi - lo) / 2, 1e-300))
    return pc, h


PL._box = box; KC = {}; IN = getattr(PL, '_stdin', IN)
for l in IN:
    if not l.strip(): continue
    try:
        q = json.loads(l); PL.HL.NEW = 0; h = json.dumps(q['K5']); K = KC.get(h) or KC.setdefault(h, PL.kit(q['K5'])); portable.reset(q.get('mode'), q.get('t', ()), q.get('d', ())); k, t = PL.leafD(K, None, PL.models(q['e']), q['lift'], q['W'], False); a = dict(text=t if k in ('dz', 'a') else None, d=portable.STATE['d'])
    except Exception as ex: a = dict(text=None, why='error %r' % ex)   # noqa: BLE001
    PL._out.write(json.dumps(a) + '\n'); PL._out.flush()
