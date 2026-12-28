import gzip
import json
import os
import sys
import time
_a = list(sys.argv)
sys.argv = [sys.argv[0]]
A = '@ROOT@'
sys.path.insert(0, A + '/p29/fast')
import tmfast_v5 as FAST
for d, m in (('/p20/mixk/py', 'mixtm4_twin_v1'), ('/p20/mixk/py', 'mixcheckE_twin_v1'), ('/p22/mixtm/py', 'm9mixr_twin_v1')):
    sys.path.append(A + d)
    __import__(m)
    sys.path.remove(A + d)
FAST.on()
sys.path.insert(0, A + '/p16/grpD/py')
import pc_twin_v1 as PC
sys.argv = _a
PS = PC.PS
G = PC.E1.ph().G
sys.path.insert(0, A + "/p09/py")
import ds_grade_v1 as H
TT = int(os.environ.get("TS_T", "24"))
DIAG = os.environ.get("TS_DIAG", "0") == "1"


def opn(f):
    return gzip.open(f, 'rt') if f.endswith('.gz') else open(f)


AX = os.environ.get('TS_AXES', '')


def axis(d):
    return d % 3 if not AX else int(AX[min(d, len(AX) - 1)])


def tryk(kind, KM, O, env, path, sgn, info):
    p = [list(x) for x in path]
    if kind == 'm':
        return G.try_m(KM, O, env, p, sgn)
    if kind == 'ps':
        with H.high(G, TT, TT):
            return PS.try_ps(KM, O, env, p, sgn, info, want_text=True)
    with H.high(G, TT, TT):
        return PC.try_pc(KM, O, env, p, sgn, info, want_text=True)


def tree(KM, O, env, sgn, kinds, maxd, st, end, path=()):
    d = len(path)
    st['nodes'] += 1
    if time.time() > end:
        st['cut'] += 1
        return None
    for k in kinds:
        info = {}
        tx = tryk(k, KM, O, env, path, sgn, info)
        if tx:
            st['n_' + k] = st.get('n_' + k, 0) + 1
            st['dep'][d] = st['dep'].get(d, 0) + 1
            return '.leaf', [tx]
        if k != 'm':
            w = '%s:%s%s' % (k, info.get('why'), '' if not info.get('bad') else str(info['bad']))
            st['why'][w] = st['why'].get(w, 0) + 1
    if d >= maxd:
        st['open'] += 1
        st['openp'].append(''.join('%d%s' % (a, '-+'[b]) for a, b in path))
        if len(st['diag']) < 3:
            wi = {'all': 1}
            with H.high(G, TT, TT):
                PC.try_pc(KM, O, env, [], sgn, wi, want_text=False)
            st['diag'].append((st['openp'][-1], wi.get('why'), wi.get('bad'), wi.get('law'), wi.get('rel')))
        return None
    ax = axis(d)
    r = [tree(KM, O, [G.RT.cres(KM, ax, h, z) for z in env], sgn, kinds, maxd, st, end, path + ((ax, h),)) for h in (False, True)]
    if r[0] is None or r[1] is None:
        return None
    return '(.node %d %s %s)' % (ax, r[0][0], r[1][0]), r[0][1] + r[1][1]


def main():
    recf, outf, maxd, secs, sel = _a[1], _a[2], int(_a[3]), float(_a[4]), _a[5]
    lifts = _a[6] if len(_a) > 6 else 'AB'
    kinds = (_a[7] if len(_a) > 7 else 'm,ps,pc').split(',')
    out = open(outf, 'w')
    for i, ln in enumerate(opn(recf)):
        if sel != 'ALL':
            if '/' in sel:
                k, n = sel.split('/')
                if i % int(n) != int(k):
                    continue
            elif str(i) not in sel.split(','):
                continue
        r = json.loads(ln)
        KM, O, env = G.root_env(PC.rec_of(r), G.kits(64, int((r.get('kit') or {'W': 192})['W'])))
        for lf in lifts:
            sgn = 1 if lf == 'A' else -1
            t0 = time.time()
            wb = {'all': 1}
            if DIAG:
                PC.try_pc(KM, O, env, [], sgn, wb, want_text=False)
            t1 = time.time()
            st = dict(nodes=0, open=0, cut=0, dep={}, why={}, openp=[], diag=[])
            res = tree(KM, O, env, sgn, kinds, maxd, st, t1 + secs)
            el = time.time() - t0
            print(i, r['id'], lf, 'CLOSED' if res else 'OPEN', 'nodes', st['nodes'], {k: v for k, v in st.items() if k.startswith('n_')},
                  'open', st['open'], 'cut', st['cut'], 'depth', sorted(st['dep'].items()), 'why', st['why'],
                  '| whole box:', wb.get('why'), wb.get('bad'), 'law', wb.get('law'), 'rel', wb.get('rel'), 'seg', wb.get('seg'),
                  'secs one leaf %.1f all %.0f' % (t1 - t0, el), 'open', st['openp'][:4], 'DIAG', st['diag'], flush=True)
            out.write(json.dumps(dict(id=r['id'], idx=i, lift=lf, ok=bool(res), tree=res[0] if res else None, leaves=res[1] if res else [],
                                      stats=st, whole={k: str(v) for k, v in wb.items()}, secs=el)) + '\n')
            out.flush()


if __name__ == '__main__':
    main()
