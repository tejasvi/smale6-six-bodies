"""closing.py: writes the text of a file HVRKM.CoreKill.CoreP<unit>V<n>, the closing of the cover M1LACore.<unit>: for every certificate and every pair that the cover names, one line says why no solution
in its tube is a configuration that the theorem has to exclude; the theorems below put these lines together in the order of the cover.

In the form of a line @ is the certificate, ~ and % its short names, & the name of its module; [i] is the i-th name of the line (a module, or behind = another name), itself written with these marks."""
import re
NAME = re.compile(r'HVRKM\.CoreKill\.CoreP(\w+)V(\d+)')
def forms(q):
    """names of a record or a pair with their marks, longest first"""
    if q.startswith('MixTMCert'): a, c = q[9:].rsplit('.', 1); return [(q, '@'), ('%s_%s' % (a, c), '~'), (a, '&')]
    p = q.split('.'); n = p[1][3:]; return [(q, '@'), (q.replace('.', '_'), '%'), ('.'.join(p[1:-1]) + '_' + p[-1], '~'), (p[1][2:], '&')] if p[1].startswith('pkcpL') else [(q, '@'), (q.replace('.', '_'), '%')]
short = lambda q: q[9:].replace('.', '_') if q.startswith('MixTMCert') else q.replace('.', '_')
def out(l, F):
    for a, b in F: l = l.replace(b, a)
    return l
def order(B):
    """certificates and pairs in the order of their lines"""
    return list(dict.fromkeys(e[1] for E, U, P in B for e in E)), list(dict.fromkeys(p[0] for E, U, P in B for p in P))
CONS = 'List.forall_mem_cons.2 ⟨'; NIL = 'List.forall_mem_nil _'
def chain(L): return ''.join(CONS + x + ', ' for x in L) + NIL + '⟩' * len(L)
def all_(b, w, cut=()):
    """the chain of a branch; cut = records whose line is of the kind kc_"""
    E, U, P = b; k = [('kc_%s' if e[1] in cut else '(CoreP.Cut.kpW_of_kp k_%s)' if w else 'k_%s') % short(e[1]) for e in E]
    return chain(k + ['CoreP.kp_union _ _ _ %s (%s)' % (k[u[0][0]], chain([k[i] for i in u[0][1:]])) for u in U])
def pairs_(b, w, cut=()): return chain([('(CoreP.Cut.kppW_of_kpp p_%s)' if w else 'p_%s') % short(p[0]) for p in b[2]])
def write(name, m, B):
    u = NAME.fullmatch(name)[1]; K, P = order(B); FK, FP = [forms(q) for q in K], [forms(q) for q in P]; fr = m['frame'].replace('\x02', 'V' + m['v']).replace('\x01', u).replace('\x03', str(sum(len(b[0]) + len(b[1]) for b in B))); a, r = fr.split('\x05', 1); used = set(m['X']); o = []; cut = {q for q, a in zip(K, m['K']) if a[0].startswith('theorem kc_')}
    def lines(D, G):
        for (t, W), F in zip(D, G):
            W = [out(x, F) for x in W]; used.update(x for x in W if x[0] != '='); t = out(t, F); o.append(re.sub(r'\[(\d+)\]', lambda q: W[int(q[1])].lstrip('='), t) if W else t)
    for l in r.split('\n'):
        if l == '\x04K': lines(m['K'], FK)
        elif l == '\x04P': lines(m['P'], FP)
        elif l[:1] == '\x04': o.append('  exact ' + (all_ if l[1] == 'A' else pairs_)(B[int(l[2])], int(l[3]), cut))
        else: o.append(l)
    return '\n'.join('import ' + x for x in a.split('\n') + sorted(used)) + '\n'.join(o)
