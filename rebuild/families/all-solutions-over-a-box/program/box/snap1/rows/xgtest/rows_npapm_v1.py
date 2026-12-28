import json, os
_J = json.load(open(os.environ['NPAPM_GEN']))
_K = _J['kinds'][os.environ['NPAPM_KIND']]
NX = int(_J['n'])
_SC = float(2 ** 80)
def _ev(t, env):
    op = t[0]
    if op == 'var':
        return env[t[1]]
    if op == 'cst':
        re, im = t[1] / _SC, t[2] / _SC
        return complex(re, im) if im != 0 else re
    if op == 'add':
        return _ev(t[1], env) + _ev(t[2], env)
    if op == 'sub':
        return _ev(t[1], env) - _ev(t[2], env)
    if op == 'mul':
        return _ev(t[1], env) * _ev(t[2], env)
    if op == 'neg':
        return -_ev(t[1], env)
    raise ValueError('op not supported in a row: %s' % op)
def rows(Z, p):
    env = [p[0], p[1], p[2]] + [Z[j] for j in range(NX)]
    return [_ev(r, env) for r in _K['rows']]
