import importlib.util
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
for q in (os.environ.get('K1_EMIT10', ''), os.path.join(HERE, '..', 'k1', 'kit5x', 'k1_emit_v10.py'), os.path.join(HERE, 'k1_emit_v10.py')):
    if q and os.path.exists(q):
        sp = importlib.util.spec_from_file_location('k1_emit_v10', q)
        E10 = importlib.util.module_from_spec(sp)
        sp.loader.exec_module(E10)
        break
LIM, BIN = float(os.environ.get('K1_LIM', '40')), float(os.environ.get('K1_BIN', '30'))
COST = dict({'m': .4, 'out': .3, 'ph': 1.2, 'up': 4., 'ang': 8., 'nil': 0., 'cert': 10.}, **json.loads(os.environ.get('K1_COST5', '{}')))
ANGK = float(os.environ.get('K1_ANGK', '1.9'))
OPEN, CLOSE = {'(': ')', '{': '}', '[': ']'}, set(')}]')
RH = re.compile(r'\(\.(node|m|ph|up|ang|out) ')
S, A, A5, UP, PH = 'CS1BK1S.Split5', 'SMK1.T5', 'SMK1.A5', 'SMK1.Up4', 'SMK1.Ph3'
KIND = {'up': 'u', 'ang': 'a', 'ph': 'p'}
NAME = {'up': 'd', 'ang': 'l', 'ph': 'q'}
TYPE = {'up': '%s.UpD5' % A, 'ang': '%s.LeafA5' % A5, 'ph': '%s.LeafPh' % PH}


def group(s, i):
    st, j = [OPEN[s[i]]], i + 1
    while st:
        c = s[j]
        if c in OPEN:
            st.append(OPEN[c])
        elif c in CLOSE:
            assert c == st.pop(), (i, j)
        j += 1
    return j


def parse(s, i=0):
    if s.startswith('.nil', i):
        return dict(k='nil', c=0., txt='.nil'), i + 4
    m = RH.match(s, i)
    assert m, s[i:i + 40]
    k, j = m.group(1), m.end()
    if k == 'node':
        q = re.compile(r'\d+').match(s, j)
        a, j2 = parse(s, q.end() + 1)
        b, e = parse(s, j2 + 1)
        d = dict(k=k, ax=int(q.group()), a=a, b=b, c=a['c'] + b['c'])
    elif k == 'out':
        q = re.compile(r'\d+').match(s, j)
        e = group(s, q.end() + 1)
        d = dict(k=k, c=COST[k])
    else:
        e = group(s, j)
        d = dict(k=k, d=s[j:e], c=ANGK * (e - j) / 1000. if k == 'ang' else COST[k])
        if k == 'ph':
            e2 = group(s, e + 1)
            d['L0'] = s[e + 1:e2]
            e = e2
        if k != 'm':
            t, e = parse(s, e + 1)
            d['t'], d['c'] = t, d['c'] + t['c']
    assert s[e] == ')', s[max(0, e - 20):e + 20]
    d['txt'] = s[i:e + 1]
    return d, e + 1


def cut(t):
    items, no = [], {'up': [], 'ang': [], 'ph': []}

    def go(n, path, chain):
        if n['c'] <= BIN or n['k'] in ('m', 'out', 'nil') or (n['k'] in KIND and n['t']['c'] == 0.):
            n['item'] = len(items)
            items.append(('t', n, path, chain, n['c']))
        elif n['k'] == 'node':
            go(n['a'], path + ((n['ax'], False),), chain)
            go(n['b'], path + ((n['ax'], True),), chain)
        else:
            k = n['k']
            n['no'] = len(no[k])
            no[k].append(n)
            n['item'] = len(items)
            items.append((KIND[k], n, path, chain, n['c'] - n['t']['c']))
            go(n['t'], path, chain + ((k, n['no']),))
    go(t, (), ())
    return items, no


def pack(cs):
    bins, cur, cc = [], [], 0.
    for i, c in enumerate(cs):
        if cur and cc + c > BIN:
            bins.append(cur)
            cur, cc = [], 0.
        cur.append(i)
        cc += c
    return bins + [cur] if cur else bins


def lift_costs(d):
    out, cen, ct = [], [], COST['cert']
    for p in d['parts']:
        t, e = parse(p['tree'])
        assert e == len(p['tree'])
        if p['rec']:
            if ct + t['c'] <= LIM:
                out.append(ct + t['c'])
            else:
                it = cut(t)[0]
                out += [ct - 1.] + [5. + sum(it[i][4] for i in b) for b in pack([x[4] for x in it])]
        else:
            cen.append(t)
    if cen:
        if 5. + sum(t['c'] for t in cen) <= LIM:
            out.append(5. + sum(t['c'] for t in cen))
        else:
            cs = [x[4] for t in cen for x in cut(t)[0]]
            out += [5. + sum(cs[i] for i in b) for b in pack(cs)]
    return out


class Pieces:

    def __init__(self, i, tree, cst, env, rg, al0):
        self.i, self.cst, self.env, self.rg, self.al0 = i, cst, env, rg, al0
        self.t, e = parse(tree)
        assert e == len(tree)
        self.items, self.no = cut(self.t)
        self.proof = {}

    def nm(self, k, u):
        return 'p%d_%s%d' % (self.i, NAME[k], u)

    def defs(self):
        i, out, H = self.i, [], 'set_option maxHeartbeats 0 in'
        for k in ('up', 'ang', 'ph'):
            for u, n in enumerate(self.no[k]):
                out += [H, 'noncomputable def %s : %s := %s' % (self.nm(k, u), TYPE[k], n['d'])]
        for j, x in enumerate(self.items):
            if x[0] == 't':
                out += [H, 'noncomputable def p%d_t%d : %s.K5 := %s' % (i, j, A, x[1]['txt'])]
        return out + [H, 'noncomputable def p%d_t : %s.K5 := %s' % (i, A, self.tt(self.t))]

    def leaf(self, n):
        return 'item' in n and self.items[n['item']][0] == 't'

    def tt(self, n):
        if self.leaf(n):
            return 'p%d_t%d' % (self.i, n['item'])
        if n['k'] == 'node':
            return '(.node %d %s %s)' % (n['ax'], self.tt(n['a']), self.tt(n['b']))
        x = self.nm(n['k'], n['no'])
        return '(.%s %s%s %s)' % (n['k'], x, ' ' + n['L0'] if n['k'] == 'ph' else '', self.tt(n['t']))

    def envp(self, path):
        r = self.env
        for a, h in path:
            r = '(CS1BK1S.Split.half K7 %d %s %s)' % (a, 'true' if h else 'false', r)
        return r

    def state(self, chain):
        al, ps = self.al0, '([] : List (ℕ × ℚ))'
        for k, u in chain:
            x = self.nm(k, u)
            if k == 'up':
                ps = '(%s.upP5 %s)' % (A, x)
            elif k == 'ang':
                al, ps = '(%s.restA %s %s)' % (A, x, al), '(%s.szP %s ++ %s)' % (A, x, ps)
            else:
                al = '(%s.restP %s %s %s %s)' % (A, x, self.no['ph'][u]['L0'], al, ps)
        return al, ps

    def prop(self, j):
        k, n, path, chain, _ = self.items[j]
        al, ps = self.state(chain)
        E = self.envp(path)
        if k == 't':
            return '%s.chk5 K7 K7_lok %s %s p%d_t%d %s %s %s' % (A, self.cst, self.rg, self.i, j, al, ps, E)
        x = self.nm(n['k'], n['no'])
        if k == 'a':
            return '%s.chkAng5 K7 K7_lok %s %s %s' % (A5, self.cst, x, E)
        if k == 'p':
            return '%s.phChk K7 K7_lok %s %s %s' % (PH, self.cst, x, E)
        return '(%s.upQ5 (%s.any (fun j => decide (j < 2))) (%s.any (fun j => decide (2 ≤ j))) %s && %s.chkUp K7 K7_lok %s %s.lf %s)' % (A, al, al, x, UP, self.cst, x, E)

    def pf(self, n):
        if self.leaf(n):
            return self.proof[n['item']]
        if n['k'] == 'node':
            return '(%s.node_of (by decide) %s %s)' % (S, self.pf(n['a']), self.pf(n['b']))
        return '(%s.%s_of %s %s)' % (S, n['k'], self.proof[n['item']], self.pf(n['t']))


def checks(name, props, costs):
    out, pr = [], {}
    for b, idx in enumerate(pack(costs)):
        s = props[idx[-1]]
        for j in reversed(idx[:-1]):
            s = '%s && (%s)' % (props[j], s)
        r = '%s_b%d' % (name, b + 1)
        out += ['set_option maxHeartbeats 0 in', 'theorem %s : (%s) = true := by decide +kernel' % (r, s)]
        for q, j in enumerate(idx):
            pr[j] = '(CS1BK1S.Split.andL %s)' % r if q < len(idx) - 1 else r
            r = '(CS1BK1S.Split.andR %s)' % r
    return out, pr


def lift(d, pkg):
    name, txt = E10.lift(d, pkg)
    q = lambda x: '%s.%s_%s' % (d['ns'], d['cert'], x)
    cst = 'DQ1bBK.DF.SCi' if d['lift'] == 'A' else '(-DQ1bBK.DF.SCi)'
    rg = '%s.rg3' % A if d.get('region') == 'diag3' else 'none'
    al0 = '(%s.alF %s)' % (A, 'true' if d.get('al', True) else 'false')
    par0 = '%s %s %s %s %s.1' % (q('pc'), q('h'), q('rR'), q('rI'), q('nw'))
    par = '%s %s %s' % (par0, rg, al0)
    H, lines, n = 'set_option maxHeartbeats 0 in', txt.split('\n'), 0
    lines = [ln if not re.match(r'def p\d+_t : SMK1\.T5\.K5 := ', ln) else 'noncomputable ' + ln for ln in lines]
    cen = [i for i, p in enumerate(d['parts']) if not p['rec']]
    for i, p in enumerate(d['parts']):
        if not p['rec'] or COST['cert'] + parse(p['tree'])[0]['c'] <= LIM:
            continue
        a = lines.index('noncomputable def p%d_t : SMK1.T5.K5 := %s' % (i, p['tree']))
        assert lines[a - 1] == H == lines[a + 1] and lines[a + 2].startswith('theorem p%d : ' % i)
        stmt = lines[a + 2][len('theorem p%d : ' % i):lines[a + 2].index(' = true := by decide +kernel')]
        path = E10.lpath([(int(x), bool(h)) for x, h in p['path']])
        pp = 'p%d_pc p%d_h p%d_rR p%d_rI p%d_nw' % (i, i, i, i, i)
        kits = 'K12 K7 K8 K4 K12_lok K7_lok'
        assert stmt == '%s.sub5 %s %s %s %s %s p%d_t' % (A, kits, par, path, pp, cst, i), stmt[:300]
        z = Pieces(i, p['tree'], cst, '(CS1BK1S.Split.envT K12 K7 K8 %s)' % pp, rg, al0)
        ck, z.proof = checks('p%d' % i, [z.prop(j) for j in range(len(z.items))], [x[4] for x in z.items])
        lines[a - 1:a + 3] = z.defs() + [H, 'theorem p%d_b0 : CS1BK1S.Split.baseB %s %s %s %s = true := by decide +kernel' % (i, kits, par0, path, pp)] + ck + [
            'theorem p%d : %s = true := %s.sub5_of p%d_b0 %s' % (i, stmt, S, i, z.pf(z.t))]
        n += 1
    if cen and 5. + sum(parse(d['parts'][i]['tree'])[0]['c'] for i in cen) > LIM:
        zs = {}
        for i in cen:
            path = E10.lpath([(int(x), bool(h)) for x, h in d['parts'][i]['path']])
            zs[i] = Pieces(i, d['parts'][i]['tree'], cst, '(CS1BK1S.Split4.env0 K12 K7 K8 %s %s)' % (par0, path), rg, al0)
            a = lines.index('noncomputable def p%d_t : SMK1.T5.K5 := %s' % (i, d['parts'][i]['tree']))
            assert lines[a - 1] == H
            lines[a - 1:a + 1] = zs[i].defs()
        a = next(k for k, ln in enumerate(lines) if ln.startswith('theorem c0 : '))
        assert lines[a - 1] == H and all(lines[a + 1 + k].startswith('theorem p%d : ' % i) for k, i in enumerate(cen))
        idx = [(i, j) for i in cen for j in range(len(zs[i].items))]
        ck, pr = checks('c0', [zs[i].prop(j) for i, j in idx], [zs[i].items[j][4] for i, j in idx])
        for k, (i, j) in enumerate(idx):
            zs[i].proof[j] = pr[k]
        new = ck
        for k, i in enumerate(cen):
            ln = lines[a + 1 + k]
            stmt = ln[len('theorem p%d : ' % i):ln.index(' = true := ')]
            new += ['theorem p%d : %s = true := %s.sub05_of (by decide) %s' % (i, stmt, S, zs[i].pf(zs[i].t))]
        lines[a - 1:a + 1 + len(cen)] = new
        n += 1
    return name, '\n'.join(lines), n


def main():
    task, pkg, res, src, manf = sys.argv[1:6]
    mx = int(sys.argv[6]) if len(sys.argv) > 6 else 50
    ok = [d for d in (json.loads(ln) for ln in open(res) if ln.strip()) if d['ok']]
    assert 0 < len(ok) <= mx, len(ok)
    os.makedirs(os.path.join(src, pkg), exist_ok=True)
    th = [lift(d, pkg) for d in ok]
    k = sum(x[2] for x in th)
    imp = ['import SMK1.TreeV5'] + (['import CS1BK1S.SplitV5'] if k else []) + ['import %s' % m for m in sorted(set(d['module'] for d in ok))] + ['import %s' % E10.KIT[w][0] for w in sorted(set(int(d['W']) for d in ok))]
    txt = imp + ['', 'set_option autoImplicit false', 'set_option maxRecDepth 200000', '',
                 '/-! %s.%s (closeSurf1b, k1_emit_cs1b_v7 = smLight1 k1_emit_v10 with %d long checks in pieces, CS1BK1S.SplitV5): %d lifts closed by the first end equation and the phase of the block energy (labels one by one, SMK1.TreeV5). Standard axioms only. -/' % (pkg, task, k, len(ok)), '',
                 E10.HDR % re.sub(r'[^A-Za-z0-9_]', '_', 'ckp_%s_%s' % (pkg, task)), '']
    txt += [t for _, t, _ in th] + ['#print axioms %s' % n for n, _, _ in th] + ['']
    fd = os.open(os.path.join(src, pkg, task + '.lean'), os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
    os.write(fd, '\n'.join(txt).encode())
    os.close(fd)
    with open(manf, 'x') as f:
        f.write('\t'.join('cert_id lift cert_term census theorem module status parts n1 n0 secs'.split()) + '\n')
        for d, (n, _, _) in zip(ok, th):
            f.write('\t'.join(str(x) for x in [d['cert_id'], d['lift'], '%s.%s_data' % (d['ns'], d['cert']), d['module'], n, '%s.%s' % (pkg, task), 'OK', len(d['parts']),
                                               '%d+%d+%d' % (d['stats']['m'], d['stats'].get('ph', 0), d['stats'].get('ang', 0)), d['stats'].get('up', 0), d['secs']]) + '\n')
    print('K1_EMIT_CS1B_V7 %s lifts %d, long checks in pieces %d' % (task, len(ok), k))


if __name__ == '__main__':
    main()
