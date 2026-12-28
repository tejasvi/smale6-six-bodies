from fastpy6_v1 import clear as _clear, install, mask
_R = {}

def clear():
    _clear()
    _R.clear()

def install_twin(TW):
    old = TW.rowq
    if getattr(old, 'fast6', False):
        return

    def rowq(D, Mm, canon, rows_canon=None):
        n = D['n']
        m2 = 2 * n
        k = (id(D['F']), id(D['F'][0]), id(D['Y']), id(D['Y1']), canon, rows_canon, tuple(D['pc']), tuple(D['h']), tuple(D['cR']), tuple(D['cI']), tuple(tuple(v) for v in D['V']))
        q = _R.get(k)
        if q is None:
            Z = [[0] * m2 for _ in range(m2)]
            q = _R[k] = ((D['F'], D['Y'], D['Y1']), old(D, Z, canon, rows_canon))
        r = list(D['rR']) + list(D['rI'])
        return [q[1][a] + sum(Mm[a][b] * r[b] for b in range(m2)) for a in range(m2)]
    rowq.fast6 = True
    TW.rowq = rowq
