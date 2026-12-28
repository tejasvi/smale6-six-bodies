import os, json, importlib.util
HERE = os.path.dirname(os.path.abspath(__file__))

def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m
NK = _load('normk_twin_v3_brs', os.path.join(HERE, 'normk_twin_v3.py'))
STEPS = {M: json.load(open(os.path.join(HERE, f'brs_steps_{M}_v1.json'))) for M in ('U', 'I')}
L = None

def bind(lib):
    global L
    L = lib
    NK.bind(lib)

def run(M, rec, Qtm):
    vals = {}

    def opnd(t):
        if t == 'Q':
            return Qtm
        if t == 'pOne':
            return L.P_ONE
        if t in vals:
            return vals[t]
        return rec[t]
    for s in STEPS[M]['steps']:
        a = [opnd(x) for x in s['args']]
        op = s['op']
        v = L.pScaleNat(256, a[0]) if op == 'pScaleNat' else NK.SCALAR[op](*a)
        vals[s['name']] = v
    return vals
_RC = {}

def _records(pg, gval, box):
    key = (id(pg), tuple(box))
    r = _RC.get(key)
    if r is None:
        if len(_RC) > 256:
            _RC.clear()
        r = _RC[key] = NK.records(pg, gval, box[4], box[5], box[6], box[7])
    return r

def brs_kill(pg, gval, box, Qtm, order=('f13', 'f23', 'f1323')):
    rec = _records(pg, gval, box)
    vals = run(pg.mode, rec, Qtm)
    K = STEPS[pg.mode]['kills']
    for k in order:
        F = vals[K[k]]
        if F.ok and L.pNz(F):
            return k
    return None
