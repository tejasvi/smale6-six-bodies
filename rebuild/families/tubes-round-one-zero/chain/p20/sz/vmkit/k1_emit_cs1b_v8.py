import importlib.util
import json
import os
import re
import sys

os.environ.setdefault('K1_ANGK', '2.6')
HERE = os.path.dirname(os.path.abspath(__file__))
sp = importlib.util.spec_from_file_location('k1_emit_cs1b_v7', os.path.join(HERE, 'k1_emit_cs1b_v7.py'))
V7 = importlib.util.module_from_spec(sp)
sp.loader.exec_module(V7)
E10, lift_costs = V7.E10, V7.lift_costs


def to6(s):
    for a, b in (('SMK1.T5.K5', 'SMK1.T6.K6'), ('SMK1.T5.', 'SMK1.T6.'), ('.sub05 ', '.sub06 '), ('.sub5 ', '.sub6 '), ('.chk5 ', '.chk6 '), ('certCell_kill_5', 'certCell_kill_6'),
                 ('SMK1.A5.LeafA5', 'SMK1.A6.LeafA6'), ('SMK1.A5.chkAng5', 'SMK1.A6.chkAng6'), ('CS1BK1S.Split5.', 'CS1BK1S.Split6.'), ('sub05_of', 'sub06_of'), ('sub5_of', 'sub6_of'),
                 ('SMK1.TreeV5', 'SMK1.TreeV6'), ('CS1BK1S.SplitV5', 'CS1BK1S.SplitV6')):
        s = s.replace(a, b)
    return s


def main():
    task, pkg, res, src, manf = sys.argv[1:6]
    mx = int(sys.argv[6]) if len(sys.argv) > 6 else 50
    ok = [d for d in (json.loads(ln) for ln in open(res) if ln.strip()) if d['ok']]
    assert 0 < len(ok) <= mx, len(ok)
    os.makedirs(os.path.join(src, pkg), exist_ok=True)
    th = [V7.lift(d, pkg) for d in ok]
    k = sum(x[2] for x in th)
    imp = ['import SMK1.TreeV6'] + (['import CS1BK1S.SplitV6'] if k else []) + ['import %s' % m for m in sorted(set(d['module'] for d in ok))] + ['import %s' % E10.KIT[w][0] for w in sorted(set(int(d['W']) for d in ok))]
    txt = imp + ['', 'set_option autoImplicit false', 'set_option maxRecDepth 200000', '',
                 '/-! %s.%s (closeSurf1b, k1_emit_cs1b_v8 = text of k1_emit_cs1b_v7 / smLight1 k1_emit_v10 with the names of version 6, %d long checks in pieces, CS1BK1S.SplitV6): %d lifts closed by the first end equation and the phase of the block energy (labels one by one, every sign choice, SMK1.TreeV6). Standard axioms only. -/' % (pkg, task, k, len(ok)), '',
                 E10.HDR % re.sub(r'[^A-Za-z0-9_]', '_', 'ckp_%s_%s' % (pkg, task)), '']
    txt += [to6(t) for _, t, _ in th] + ['#print axioms %s' % n for n, _, _ in th] + ['']
    fd = os.open(os.path.join(src, pkg, task + '.lean'), os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
    os.write(fd, '\n'.join(txt).encode())
    os.close(fd)
    with open(manf, 'x') as f:
        f.write('\t'.join('cert_id lift cert_term census theorem module status parts n1 n0 secs'.split()) + '\n')
        for d, (n, _, _) in zip(ok, th):
            f.write('\t'.join(str(x) for x in [d['cert_id'], d['lift'], '%s.%s_data' % (d['ns'], d['cert']), d['module'], n, '%s.%s' % (pkg, task), 'OK', len(d['parts']),
                                               '%d+%d+%d' % (d['stats']['m'], d['stats'].get('ph', 0), d['stats'].get('ang', 0)), d['stats'].get('up', 0), d['secs']]) + '\n')
    print('K1_EMIT_CS1B_V8 %s lifts %d, long checks in pieces %d' % (task, len(ok), k))


if __name__ == '__main__':
    main()
