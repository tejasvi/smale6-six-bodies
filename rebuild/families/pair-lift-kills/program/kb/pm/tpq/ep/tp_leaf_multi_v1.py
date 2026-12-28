""
import sys, os
sys.set_int_max_str_digits(0)
A = '@KIT@/kb/src/'; sys.path[:0] = [A + 's41/szb/tw', A + 's41/out/keEP']; _sv = list(sys.argv); sys.argv = ['x']
import ep_twin_v1 as EP  # noqa: E402
import eb_twin_v2 as EB  # noqa: E402
import ec_twin_v1 as EC  # noqa: E402
sys.argv = _sv; T, G = EP.T, EP.G; KS = {}


def leaf(q):
    if not KS: KS['k'] = G.kits(64, int(os.environ.get('PK_W', '160')))[5]; KS['o'] = G.C.rops(KS['k'])
    K = KS['k']; assert K.S == q['K5'][1]
    e = [tuple(T.PM(int(u[0]), int(u[1]), int(u[2])) for u in z) for z in q['e5']]; W = []
    for nm, M in (('EB', EB), ('EC', EC), ('EP', EP)):
        try: x, why, w = M.leaf(K, K, KS['o'], e, [], 1 if q['lift'] == 'A' else -1)
        except Exception as ex: W.append(nm + ' fault ' + repr(ex)[:50]); continue  # noqa: BLE001
        if x: return dict(kind='tp', text=nm + '|' + (x if isinstance(x, str) else x[1]))
        W.append(nm + ' ' + str(why)[:22])
    return dict(kind=None, why=' ; '.join(W)[:200])
