#!/usr/bin/env python3
""
import json, os, sys
AR = sys.argv[:]
import pm_leafserver_v1 as PL
sys.argv = AR
D, KS = PL.D, {}
PL._out.write(json.dumps(dict(ready=1)) + '\n'); PL._out.flush()
for ln in PL._stdin:
    try:
        q = json.loads(ln)
        if q.get('op') == 'quit': break
        k = json.dumps(q['K'])
        if k not in KS: D.setw(160); KS[k] = PL.kit(q['K'])
        K4 = KS[k]; D.K, D.O = K4, PL.G.C.rops(K4)
        PL.HL.NEW = 0 if q.get('noe') else 1
        kd, tx = PL.leafD(K4, None, PL.models(q['env9']), q['lift'], 160); r = dict(kind=kd, text=tx if kd else None, why=None if kd else tx)
    except Exception as ex:
        import traceback; r = dict(kind=None, why='error ' + repr(ex)[:160], tb=traceback.format_exc()[-1500:])
    PL._out.write(json.dumps(r) + '\n'); PL._out.flush()
