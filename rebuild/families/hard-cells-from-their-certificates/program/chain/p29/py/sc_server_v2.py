import json, os as _o, sys
if _o.environ.get('SC_AUDIT'):
    _A = open(_o.environ['SC_AUDIT'], 'a'); sys.addaudithook(lambda e, a: _A.write(str(a[0]) + '\n') if e == 'open' and str(a[0]).startswith('/') and _A.fileno() != a[0] else None)
G0 = '@ROOT@/'; IN = sys.stdin; sys.path[:0] = [G0 + 'p02/suppB/sc', G0 + 'p05/pm']; import os
os.environ['HL_NEW'] = '0'; sys.argv = ['x']
import sc_on
import pm_leafserver_v2 as PL
assert PL.HL.PROG == 'dz_prog_sc_v1', PL.HL.PROG
if os.environ.get('ZDF', '1') == '1':
    sys.path.insert(0, G0 + 'p36/lightC/more'); import mixtm4_fast_v3 as MF_
    MF_.install()
KC = {}; IN = getattr(PL, '_stdin', IN)
for l in IN:
    if not l.strip(): continue
    try:
        q = json.loads(l); PL.HL.NEW = 0; h = json.dumps(q['K5']); K = KC.get(h) or KC.setdefault(h, PL.kit(q['K5'])); k, t = PL.leafD(K, None, PL.models(q['e']), q['lift'], q['W'], False); a = dict(kind=k, text=t) if k in ('dz', 'a') else dict(kind=None, why=str(t)[:80])
    except Exception as ex: a = dict(kind=None, why='error %r' % ex)
    PL._out.write(json.dumps(a) + '\n'); PL._out.flush()
