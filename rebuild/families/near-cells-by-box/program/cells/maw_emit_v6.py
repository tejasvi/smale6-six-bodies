import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(3):
    ROOT_ = os_.path.dirname(ROOT_)
import sys, json
H = ROOT_ + '/program/cells/'
sys.path.insert(0, H)
import maw_emit_v5 as E5R
M4 = E5R.M4
old = M4.entry

def entry(c, a, d, pairs, S, SA=M4.M.SA, SF=M4.M.SF):
    try:
        return old(c, a, d, pairs, S)
    except AssertionError as ex:
        if not (ex.args and isinstance(ex.args[0], tuple) and (ex.args[0][0] == 'parts')):
            raise
    names, ks = (S[a][4], S[a][5])
    C = json.load(open(d['file']))
    DC, P, h, U = M4.PR.cert_record(C)
    K = SF.Kills(dict(zip(names, ks)))
    r = SF.best(DC, K)
    tag = lambda T: ('leaf', T[1], T[2], r[0]) if T[0] == 'leaf' else ('cut', T[1], T[2], tag(T[3]), tag(T[4]))
    if r is not None and r[0] in names:
        kl = ('parts', tag(r[1]), names, r[2])
    else:
        q = SA.tree_any(DC, K, 0.99, 12, 2048)
        assert q, ('parts', c, 'also with depth 12')
        kl = ('parts', q[0], names, q[1])
    return dict(c=c, lab='%s_%d' % c, a=a, DC=DC, P=P, h=h, U=U, rect=M4.PR.rects(DC), kl=kl, C=C)
M4.entry = entry
if __name__ == '__main__':
    E5R.mode_root(sys.argv[2], sys.argv[3], sys.argv[4], float(sys.argv[5]) if len(sys.argv) > 5 else 0.12)
