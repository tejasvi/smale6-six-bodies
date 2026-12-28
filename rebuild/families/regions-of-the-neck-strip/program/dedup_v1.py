#!/usr/bin/env python3

import re, sys
DCL = re.compile(r'^(?:@\[[^\]]*\] )?(?:noncomputable )?(abbrev|def|theorem|lemma) (\w+)')
DEF = re.compile(r'^(?:noncomputable )?(?:abbrev|def) (\w+) : (.*?) := (.+)$')
THM = re.compile(r'^theorem (\w+) : (.*) := by decide \+kernel\s*$')
WORD = re.compile(r"(?<![\w.'])([A-Za-z_]\w*)(?![\w'])")

def run(fn):
    lines = [l.rstrip('\n') for l in open(fn)]
    out, seen, ns, nm, n, r = [], {}, [], {}, 0, 0
    for ix, t in enumerate(lines):
        one = ix + 1 >= len(lines) or not lines[ix + 1].startswith((' ', '\t', ']'))
        if t.startswith('namespace '):
            ns.append(t.split()[1]); nm = {}
        elif t.startswith('end ') and ns and t.split()[1:] == [ns[-1]]:
            ns.pop()
        m = THM.match(t)
        if m and one:
            n += 1
            st, bad = m.group(2), False
            for _ in range(6):
                ws = [w for w in dict.fromkeys(WORD.findall(st)) if w in nm]
                if not ws:
                    break
                if any(nm[w] is None for w in ws):
                    bad = True
                    break
                st = WORD.sub(lambda x: nm.get(x.group(1), x.group(1)), st)
            else:
                bad = True
            key = ('.'.join(ns), m.group(2)) if bad else st
            if key in seen:
                r += 1
                t = 'theorem %s : %s := %s' % (m.group(1), m.group(2), seen[key])
            else:
                seen[key] = '.'.join(ns + [m.group(1)])
        d = DCL.match(t)
        if d:
            m = DEF.match(t)
            nm[d.group(2)] = '(' + m.group(3).strip() + ' : ' + m.group(2) + ')' if (m and one and d.group(1) != 'theorem') else None
        out.append(t)
    open(fn, 'w').write('\n'.join(out) + '\n')
    return n, r

if __name__ == '__main__':
    for f in sys.argv[1:]:
        n, r = run(f)
        print('DEDUP %s decide theorems %d replaced %d' % (f.split('/')[-1], n, r))
