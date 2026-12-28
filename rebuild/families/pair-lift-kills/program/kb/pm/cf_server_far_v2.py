#!/usr/bin/env python3
""
import json, os, sys
AR = sys.argv[:]
os.environ.setdefault('HL_NEW', '1')
import pm_leafserver_v2 as PL  # noqa: E402
try:
    import fast_on; fast_on.on(PL)      
except ImportError:
    pass
sys.argv = AR
D, KS = PL.D, {}
FAR = os.environ.get('HL_PROG', 'dz_prog_v9') != 'dz_prog_v9'
PL._out.write(json.dumps(dict(ready=1, prog='far' if FAR else 'std')) + '\n'); PL._out.flush()
for ln in PL._stdin:
    try:
        q = json.loads(ln)
        if q.get('op') == 'quit': break
        k = json.dumps(q['K'])
        if k not in KS: D.setw(int(os.environ.get('PK_W', '160'))); KS[k] = PL.kit(q['K'])
        K4 = KS[k]; D.K, D.O = K4, PL.G.C.rops(K4); sw = bool(q.get('swap')); why = None
        PL.HL.NEW = 0 if (FAR or q.get('noe') or sw) else 1
        kd, tx = PL.leafD(K4, None, PL.models(q['env9']), q['lift'], int(os.environ.get('PK_W', '160')), sw)
        if kd == 'e' and 'kd := 5' in tx: kd, why = None, 'e with a segment of kind 5'
        if kd == 'a' and sw: kd, why = None, 'mass sign on exchanged registers: ask the plain order'
        r = dict(kind=kd, text=tx if kd else None, why=None if kd else (why or tx), prog='far' if FAR else 'std', swap=sw)
    except Exception as ex:  # noqa: BLE001
        import traceback; r = dict(kind=None, why='error ' + repr(ex)[:160], tb=traceback.format_exc()[-1500:])
    PL._out.write(json.dumps(r) + '\n'); PL._out.flush()
