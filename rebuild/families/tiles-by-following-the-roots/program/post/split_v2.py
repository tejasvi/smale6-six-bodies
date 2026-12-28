#!/usr/bin/env python3
#
#
# yet (build/<M>.olean + "Exit status: 0") is rewritten so that each class check over a chunk is proved in parts with PDH2SplitV1 (red_split / far_split): parts of N10 classes
# (default 1) when the node's order K is 7 or more, else of N6 (default 2). Name and statement of every chk_cl_X_Y stay the same, so no other module changes. The emitted text is
# kept in presplit/<M>.lean; SPLIT_<PIECE>.txt lists module, sha256 before, sha256 after, number of split checks. Runs again harmlessly (a module with a presplit copy is left).
import glob, hashlib, os, re, sys
T, P = sys.argv[1:3]; N10 = int(sys.argv[3]) if len(sys.argv) > 3 else 1; N6 = int(sys.argv[4]) if len(sys.argv) > 4 else 2
sha = lambda b: hashlib.sha256(b).hexdigest()
size = {}
for f in glob.glob(T + '/*.lean'):
    for l in open(f):
        m = re.match(r'(?:noncomputable )?def (ch_\d+_\d+) : List ClassCert := \[([^\]]*)\]', l)
        if m: size[m.group(1)] = len([x for x in m.group(2).split(',') if x.strip()])
pat = re.compile(r'^theorem (chk_cl_\d+_\d+) : ((?:C41T1\.FAR\.)?checkNodeClasses(Red|Far)) (\S+) (\S+) (.*) (ch_\d+_\d+) = true := by decide \+kernel$')
os.makedirs(T + '/presplit', exist_ok=True); rows = []
for f in sorted(glob.glob('%s/C41T_%s_P*.lean' % (T, P))):
    M = os.path.basename(f)[:-5]; o = '%s/build/%s.olean' % (T, M); g = '%s/logs/%s.log' % (T, M); keep = '%s/presplit/%s.lean' % (T, M)
    if os.path.exists(keep): continue
    if os.path.exists(o) and os.path.getsize(o) and os.path.exists(g) and 'Exit status: 0' in open(g).read(): continue
    raw = open(f, 'rb').read(); out = []; ns = 0
    for l in raw.decode('ascii').split('\n'):
        m = pat.match(l)
        if not m: out.append(l); continue
        nm, fn, kind, p, k, args, ch = m.groups(); n = N10 if (k.isdigit() and int(k) >= 7) else N6; c = size.get(ch)
        if c is None: sys.exit('size of %s unknown (%s)' % (ch, M))
        if c <= n: out.append(l); continue
        lem = 'PDH2.SplitV1.' + ('red_split' if kind == 'Red' else 'far_split'); parts = []; cur = ch; r = c; i = 1; head = '%s %s %s %s' % (fn, p, k, args)
        while r > n: parts.append(('%s_s%d' % (nm, i), '(%s.take %d)' % (cur, n))); cur = '(%s.drop %d)' % (cur, n); r -= n; i += 1
        parts.append(('%s_s%d' % (nm, i), cur))
        for a, e in parts: out.append('theorem %s : %s %s = true := by decide +kernel' % (a, head, e))
        ex = parts[-1][0]
        for a, e in reversed(parts[:-1]): ex = '(%s _ _ _ _ _ _ _ _ _ _ _ _ %d %s %s)' % (lem, n, a, ex)
        out.append('theorem %s : %s %s = true := %s' % (nm, head, ch, ex[1:-1])); ns += 1
    if not ns: continue
    k = next((j for j, l in enumerate(out) if l.startswith('import ')), None)   # v2: after the first import line, whatever it names (large-s modules import C41PfaffLargeSHoldOps_v1)
    if k is None: sys.exit('no import line in ' + M)
    new = '\n'.join(out[:k + 1] + ['import PDH2SplitV1'] + out[k + 1:]).encode('ascii')
    open(keep, 'wb').write(raw); open(f + '.new', 'wb').write(new); os.replace(f + '.new', f); rows.append((M, sha(raw), sha(new), ns))
if rows:
    with open('%s/SPLIT_%s.txt' % (T, P), 'a') as h:
        if h.tell() == 0: h.write('# split_piece_v2.py: checks proved in parts with PDH2SplitV1, same names and statements; module, sha256 emitted, sha256 built, split checks\n')
        for r in rows: h.write('%s\t%s\t%s\t%d\n' % r)
print('SPLIT %s: %d modules, %d checks' % (P, len(rows), sum(r[3] for r in rows)))
