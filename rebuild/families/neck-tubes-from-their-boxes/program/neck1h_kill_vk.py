"""neck1h_kill_vk.py: kill programs of the w-free chart Ok.
'Ok0' = the K form of chart O alone: the program of neck1h_kill_v5e, chart O, with only the nodes that its outputs 2 .. 25 need (no M5, no 1 / A1, A1 = u3^2 (1 - x^3), so it also evaluates on boxes with x^3 = 1); the output slots 0, 1
(M5, A1) repeat slot 2 so that all other output numbers stay.  Denominators u2^2, u3^2, x^2, y^2, e^2.  Records: K atoms only; the atom of 1 - y^3 is not asked (chart Ok does not need it).
'O2', 'O3p', 'O3m' = the programs of chart O unchanged (neck1h_kill_v9, v13), without the atom of 1 - y^3."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, os.path.dirname(HERE)); sys.path.insert(0, os.path.join(os.path.dirname(HERE), 'ptmlib'))
import neck1h_kill_v5e as KE

ARGS = {'add': (1, 2), 'sub': (1, 2), 'mul': (1, 2), 'neg': (1,), 'smul': (2,), 'rcp': (1,)}


def prune(KP, KO, keep):
    """nodes needed by the outputs keep; other output slots repeat keep[0]; back-offsets, rcp seed numbers renewed (old number -> new number in the returned map)"""
    need, st = set(), [KO[k] for k in keep]
    while st:
        i = st.pop()
        if i in need: continue
        need.add(i); st += [i - KP[i][a] for a in ARGS.get(KP[i][0], ())]
    L = sorted(need); new = {i: j for j, i in enumerate(L)}; sd, out = {0: 0}, []
    for i in L:
        n = list(KP[i])
        for a in ARGS.get(n[0], ()): n[a] = new[i] - new[i - n[a]]
        if n[0] == 'rcp': sd.setdefault(n[2], len(sd)); n[2] = sd[n[2]]
        out.append(tuple(n))
    return out, [new[KO[k]] if k in keep else new[KO[keep[0]]] for k in range(len(KO))], sd, new


_C = {}


def prog_ok0():
    if 'x' not in _C:
        KP, KO, CHK, DENS, lay = KE._prog('O')[:5]; P, O, sd, new = prune(KP, KO, list(range(2, len(KO)))); inv = {v: k for k, v in sd.items()}
        _C['x'] = (P, O, {k: new[v] for k, v in CHK.items() if v in new}, [new[DENS[inv[j] - 1]] for j in range(1, len(sd))], dict(lay))
    return _C['x']


