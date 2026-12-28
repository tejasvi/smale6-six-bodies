""
import json, os, sys
sys.path.insert(0, '@KIT@/kb/src/s42/sz/size'); AV = sys.argv; sys.argv = ['x']
import sz_size_v4 as S  # noqa: E402
sys.argv = AV; old = S.steps; V, mul, add, sub = S.V, S.mul, S.add, S.sub


def steps(sgn):
    p = old(sgn); ce = lambda s, x: dict(slot=s, kind='ce', x=x); new = {21: ce(21, mul(V(17), V(18))), 22: ce(22, add(V(21), add(mul(V(0), V(18)), mul(V(1), V(17))))), 30: ce(30, mul(add(sub(V(25), V(26)), V(27)), V(24))), 31: ce(31, mul(V(30), V(30))), 32: ce(32, mul(mul(V(22), V(22)), V(22))), 33: ce(33, mul(V(31), S.ONE)), 34: ce(34, mul(V(32), V(33)))}
    return [new.get(x['slot'], x) for x in p]


if os.environ.get('SZ_OLDPROG') != '1': S.steps = steps
if __name__ == '__main__':
    lst, out, M, r, DM, TL = AV[1], AV[2], int(AV[3]), int(AV[4]), int(AV[5]), float(AV[6]); o = open(out, 'a')
    for n, l in enumerate(open(lst)):
        if n % M != r or not l.strip(): continue
        d = json.loads(l); rc = d.get('rec') or d
        try: x = S.part_leaves(rc, d['lift'], DM, TL)
        except Exception as e: x = dict(open='ERROR %r' % e, leaves=[])  # noqa: BLE001
        o.write(json.dumps(dict(constant=d['constant'], lift=d['lift'], part=d.get('part'), open=x['open'], n_leaves=len(x['leaves']), room=x.get('room'), runs=x.get('runs'), depth=x.get('depth'), share=x.get('share'), sign=x.get('sign'), secs=x.get('secs'), leaves=x['leaves'], tree=x.get('tree'), obox=x.get('obox'))) + '\n'); o.flush()
