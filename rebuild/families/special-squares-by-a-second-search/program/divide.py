"""The two steps after nine squares had been written: all data marked `noncomputable`, and long checks proved in parts of one or two solutions. Name and statement of every check stay the same."""
import re
CHECK = re.compile(r'^theorem (chk_cl_\d+_\d+) : ((?:C41T1\.FAR\.)?checkNodeClasses(Red|Far)) (\S+) (\S+) (.*) (ch_\d+_\d+) = true := by decide \+kernel$')
def mark(t): return re.sub(r'(?m)^(private )?def ', lambda m: 'private noncomputable def ' if m[1] else 'noncomputable def ', t)
def sizes(texts):
    """how many solutions each list of a square has"""
    S = {}
    for t in texts:
        for m in re.finditer(r'(?m)^(?:noncomputable )?def (ch_\d+_\d+) : List ClassCert := \[([^\]]*)\]', t): S[m[1]] = len([x for x in m[2].split(',') if x.strip()])
    return S
def divide(t, S):
    """parts of one solution when the order is 7 or more, else of two"""
    out = []; n = 0
    for l in t.split('\n'):
        m = CHECK.match(l)
        if not m: out.append(l); continue
        name, fn, kind, p, k, args, ch = m.groups(); w = 1 if k.isdigit() and int(k) >= 7 else 2; c = S[ch]
        if c <= w: out.append(l); continue
        lemma = 'PDH2.SplitV1.' + ('red_split' if kind == 'Red' else 'far_split'); parts = []; cur = ch; r = c; i = 1; head = '%s %s %s %s' % (fn, p, k, args)
        while r > w: parts.append(('%s_s%d' % (name, i), '(%s.take %d)' % (cur, w))); cur = '(%s.drop %d)' % (cur, w); r -= w; i += 1
        parts.append(('%s_s%d' % (name, i), cur)); out += ['theorem %s : %s %s = true := by decide +kernel' % (a, head, e) for a, e in parts]; ex = parts[-1][0]
        for a, e in reversed(parts[:-1]): ex = '(%s _ _ _ _ _ _ _ _ _ _ _ _ %d %s %s)' % (lemma, w, a, ex)
        out.append('theorem %s : %s %s = true := %s' % (name, head, ch, ex[1:-1])); n += 1
    if not n: return t
    t = '\n'.join(out); a = 'import C41PfaffHoldRedOps_v1\n'; return t.replace(a, a + 'import PDH2SplitV1\n')
