"""The Lean text of one module: up to 25 certificates of one zero, or the certificate of one pair."""
import hashlib, json, re, sys
if hasattr(sys, 'set_int_max_str_digits'): sys.set_int_max_str_digits(0)
HEAD = ['', 'set_option autoImplicit false', '']
# three library files give the test for a single zero, three the test for a pair: the same statement, another proof
SINGLE = {'3': ('NKDSharp.CheckV2', 'by decide +kernel'), 'f': ('FGCE2.NK1.RowsG2', 'FGCE2.NK1.V2.ok_of_fast2_v2 cert (by decide +kernel)'), 'g': ('FE2NK.Top', 'FE2NK.cert2 cert (by decide +kernel)')}
PAIR = {'1': ('NKDSharpPR.LinkP1d', 'by decide +kernel'), '2': ('NKDSharpPR.CheckP1', 'by decide +kernel'), '3': ('LBHPT.FastP1V1', 'LBHPT.FP1.ok_of_fastP1 cert (by decide +kernel)')}
STORED = {'zero': '/-! # %s (k2h11B1, py_cert/k2h_certpack_v2.py = s11memB1 rb_certpack_v1 + version 2): %d certificates of zero %s (version 2) -/', 'pair': '/-! # %s (lbHcornerS1L, pt/pair_mod_v2.py): pair certificate %s, sha16 %s (nkdSharp1 checkP1, real weights) -/'}
FIELDS = ['G', 'E', 'rhoC', 'ucR', 'ucI', 'xA', 'xB', 'lam', 'rd', 'ell']; ZERO = FIELDS + ['degUsed', 'uPolys', 'ys', 'kP']; BOTH = FIELDS + ['degUsed', 'uPolys', 'ys', 'kP', 'wR', 'wI', 'J', 'D0R', 'D0I']


def number(v): return '[%s]' % ', '.join(map(str, v)) if isinstance(v, list) else str(v)
def plain(name): return re.sub(r'[^A-Za-z0-9_]', lambda m: '_T_' if m.group(0) == '~' else '_', name)


def zero_text(tree, zero, k, nodes, certs, form):
    load, proof = SINGLE[form]; name = 'LBHPT.%s.%s' % (tree, plain(zero)); out = ['import ' + load] + HEAD + [STORED['zero'] % ('%sC%d' % (name, k), len(certs), zero), '']
    for n, c in zip(nodes, certs):
        out += ['namespace %s.n%d' % (name, n), 'noncomputable def cert : NKDSharp.V2.NKCert2 where'] + ['  %s := %s' % (f, number(c[f])) for f in ZERO] + ['theorem cert_ok : NKDSharp.V2.checkNK2 cert = true := ' + proof, 'end %s.n%d' % (name, n), '']
    return '\n'.join(out + ['#print axioms %s.n%d.cert_ok' % (name, n) for n in nodes]) + '\n'


def pair_text(tree, node, names, c, form):
    load, proof = PAIR[form]; module = 'LBHPT.%s.P%d' % (tree, node); key = hashlib.sha256(json.dumps({f: c[f] for f in BOTH}, sort_keys=True).encode()).hexdigest()[:16]
    out = ['import ' + load] + HEAD + [STORED['pair'] % (module, '%s#%d' % (names, node), key), '', 'namespace ' + module, '', 'noncomputable def cert : NKDSharp.PR.NKCertP where'] + ['  %s := %s' % (f, number(c[f])) for f in BOTH]
    text = '\n'.join(out + ['', 'theorem cert_ok : NKDSharp.PR.checkP1 cert = true := ' + proof] + ['theorem real_ok : NKDSharp.PR.realOK cert = true := by decide +kernel'] * (form == '1') + ['theorem j_lt : cert.J < 10 := by decide +kernel', '', 'end ' + module, '', '#print axioms %s.cert_ok' % module] + ['#print axioms %s.real_ok' % module] * (form == '1')) + '\n'
    return text.replace('pair_mod_v2.py', 'pair_mod_v1.py', 1) if form == '1' else text      # form 1: one tree, an older head and one more theorem
