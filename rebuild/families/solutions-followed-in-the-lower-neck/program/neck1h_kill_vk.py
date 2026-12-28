"""neck1h_kill_vk"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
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


if __name__ == '__main__':
    P, O, CHK, DENS, lay = prog_ok0(); nm = {v: k for k, v in CHK.items()}; print('nodes', len(P), 'of', len(KE._prog('O')[0]), 'outputs', len(O), O, 'denominators', [nm.get(d, d) for d in DENS], 'rcp', [n[2] for n in P if n[0] == 'rcp'])
