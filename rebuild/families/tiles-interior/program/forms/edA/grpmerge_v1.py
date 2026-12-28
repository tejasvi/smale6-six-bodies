#!/usr/bin/env python3

import glob, json, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from conv_w_v1 import conv
d, tg = sys.argv[1:3]
WMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 10
tag = 'MMU_' + tg
P = lambda n, e='.lean': '%s/%s%s' % (d, n, e)
jf = P('grpmerge_' + tg, '.json')
num = lambda n: int(n.rsplit('_W', 1)[1])

def put(p, t):
    open(p + '.tmp', 'w').write(t)
    os.replace(p + '.tmp', p)

def cut(t):

    i = t.index('\n/-!')
    return re.findall(r'^import (\S+)$', t[:i], re.M), re.findall(r'^set_option .*$', t[:i], re.M), t[i + 1:].rstrip('\n') + '\n'

def join(ts):
    im, op, bd = [], [], []
    for t in ts:
        a, b, c = cut(t)
        im += [x for x in a if x not in im]
        op += [x for x in b if x not in op]
        bd.append(c)
    im.sort(key=lambda x: x.startswith('MMU_'))
    return '\n'.join(['import ' + x for x in im] + [''] + op + ['']) + '\n' + '\n'.join(bd)

def finish(M):

    new = {w: b for b, ws in M['blocks'].items() for w in ws}
    nt = 0
    for f in M['users']:
        t = open(P(f)).read()
        ls, seen = [], set()
        for l in t.split('\n'):
            w = l[7:].strip() if l.startswith('import ') else ''
            if w in new:
                if new[w] in seen:
                    continue
                seen.add(new[w])
                l = 'import ' + new[w]
            ls.append(l)
        if '\n'.join(ls) != t:
            put(P(f), '\n'.join(ls))
            nt += 1
    J = json.load(open(P(tg, '.json')))
    if any(m in new for m in J['modules']):
        o = []
        for m in J['modules']:
            m = new.get(m, m)
            if m not in o:
                o.append(m)
        J['modules'] = o
        J['group_check'] = 'NPSREF1G closed tube check, blocks of %d (npsRef1 grpmerge_v1)' % WMAX
        put(P(tg, '.json'), json.dumps(J))
    for w in new:
        if os.path.exists(P(w)):
            os.replace(P(w), P(w, '.lean.single'))
    os.replace(jf, jf + '.done')
    return nt

def main():
    if os.path.exists(jf):
        finish(json.load(open(jf)))
    J = json.load(open(P(tg, '.json')))
    mods = J['modules']
    ws = [m for m in mods if re.fullmatch(re.escape(tag) + r'_W\d+', m) and num(m) < 100000 and os.path.exists(P(m)) and not os.path.exists(P(m, '.ok'))]
    if not ws:
        print('GRPMERGE none')
        return
    S, users, bad = set(ws), {}, set()
    for f in glob.glob(P(tag + '_*')):
        m = os.path.basename(f)[:-5]
        if m in S:
            continue
        h = open(f).read(400000).split('\nnamespace ', 1)[0]
        q = [x for x in re.findall(r'^import (\S+)$', h, re.M) if x in S]
        if q:
            if os.path.exists(P(m, '.ok')) or m not in mods:
                bad |= set(q)
            else:
                users[m] = q
    done, blocks, k, nc, ng = set(), {}, 100000 + sum(1 for m in mods if re.fullmatch(re.escape(tag) + r'_W1\d{5}', m)), 0, 0
    for m in sorted(users, key=lambda m: (m.rsplit('_', 1)[1][0], int(re.search(r'\d+$', m).group(0)))):
        cur, wt = [], 0
        q = sorted((w for w in users[m] if w not in bad and w not in done), key=num)
        for w in q + [None]:
            if w is not None:
                t = open(P(w)).read()
                g = 4 if re.search(r': MmGrp\.GrpT := ⟨⟨\w+, \w+, \w+⟩, \d+, 3, ', t) else 1
                n = conv(t)
            if cur and (w is None or wt + g > WMAX):
                b = '%s_W%d' % (tag, k)
                k += 1
                for e in ('.ok', '.olean', '.sha', '.lean_new', '.out_new'):
                    if os.path.exists(P(b, e)):
                        os.replace(P(b, e), P(b, e + '.stale'))
                old, neu = join([x[1] for x in cur]), join([x[2] for x in cur])
                if neu != old:
                    put(P(b, '.lean_old'), old)
                elif os.path.exists(P(b, '.lean_old')):
                    os.replace(P(b, '.lean_old'), P(b, '.lean_old.stale'))
                put(P(b), neu)
                blocks[b] = [x[0] for x in cur]
                cur, wt = [], 0
            if w is not None:
                cur.append((w, t, n or t))
                wt += g
                done.add(w)
                ng += 1
                nc += n is not None
    if not blocks:
        print('GRPMERGE none')
        return
    put(jf, json.dumps(dict(blocks=blocks, users=[m for m in users if any(w in done for w in users[m])])))
    nt = finish(json.load(open(jf)))
    print('GRPMERGE groups %d closed %d blocks %d tiles %d' % (ng, nc, len(blocks), nt))

if __name__ == '__main__':
    main()
