"""write_kills.py: the text of one module of kills: for each of up to 25 certified tubes the six kills (theorem k6) and, in the standard chart, the facts of the tube (theorem facts).
The numbers are found by solve() and written by block() of pc_emit_v8 or pc_emit_v4. The modules were written in six editions of one program; they differ in the kinds of tests that are tried (v4: E, H, T; v8: E, H, P, F, D, T),
in the imported file, in the names of the theorems on the pieces of a tube, and in the comment at the head."""
import re, sys, os
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); os.environ['NKPY'] = os.environ['T1PY'] = HERE; os.environ['T1'] = '1'
for x in ('MAXP', 'KINDS', 'CVER', 'CUTW', 'PTAU'): os.environ.pop(x, None)
import same_digits
import pc_emit_v8 as E8
import pc_emit_v4 as E4

HEAD = {1: 'f5Prod2 k6w_v9.py = f5Prod1 k6w_v5 with lbHcS1K1 pc_emit_v8.py', 2: 'f5Prod2 k6w_v8.py = f5Prod1 k6w_v5 with lbHcS1K1 pc_emit_v4.py', 3: 'f5Prod1 k6w_v10.py with lbHcS1K1 pc_emit_v8.py', 4: 'f5Prod1 k6w_v7.py with lbHcS1K1 pc_emit_v4.py', 5: 'f5Prod1 k6w_v7.py with lbHcS1K1 pc_emit_v4.py', 6: 'f5Prod1 k6w_v5.py with lbHcS1K1 pc_emit_v4.py'}
PAIR = {1: 'energy / HOLD in pair form / T1', 2: 'energy / HOLD in pair form / T1', 3: 'energy / HOLD or cone in pair form / T1', 4: 'energy / HOLD in pair form / T1', 5: 'energy / HOLD in pair form / T1', 6: 'energy / HOLD in pair form / T1'}


def data(b): return re.sub(r'(?m)^def ', 'noncomputable def ', b)


def names2(b, whole):
    """edition 2: the theorems on pieces are called kt<i>"""
    b = data(b)
    if whole: return b
    b = re.sub(r"^theorem k(\d+) : KOnZ (.*)$", lambda m: "theorem kt%s : KOnZ %s" % (m[1], re.sub(r" k(\d+) k(\d+)$", r" kt\1 kt\2", m[2]) if ":= KOnZ.cut" in m[2] else m[2]), b, flags=re.M)
    assert b.count("\n  exact k0\n") == 1; return b.replace("\n  exact k0\n", "\n  exact kt0\n")


def names3(b):
    """editions 3 and 5: the theorems on pieces are called kp<i>; the theorem k6 keeps its name"""
    b = data(b).replace("theorem k6 (M : Set", "theorem @K6@ (M : Set"); b = re.sub(r"\bk(\d+)\b", r"kp\1", b); return b.replace("theorem @K6@ (M : Set", "theorem k6 (M : Set")


def text(module, cmod, edition, tag, nodes, certs):
    P = E8 if edition in (1, 3) else E4; ns = re.sub(r'K\d+$', '', module); cns = re.sub(r'C\d+$', '', cmod); blocks, prints = [], []
    for n in nodes:
        r = dict(certs[n], node=n, tag=tag); tn = '%sN%d' % (tag, n); cm = '%s.n%d' % (cns, n); second = 'kP' in r
        cert = cm + ('.cert.toNKCert' if second else '.cert'); snd = '(NKDSharp.V2.checkNK2_sound _ %s.cert_ok)' % cm if second else '(nkSound_of_checkNK _ %s.cert_ok)' % cm
        t, st = P.solve(r)
        if t is None: raise SystemExit('no kill found for %s, node %d: the certificate is not the one of the release' % (module, n))
        b = P.block(r, t, cert, snd, tn); b = names2(b, t[0] == 'whole') if edition == 2 else names3(b) if edition in (3, 5) else data(b) if edition == 4 else b
        blocks.append(b); prints += [tn + '.k6'] + ([tn + '.facts'] if 'theorem facts ' in b else [])
    o = 'import LBHCNK.%s\nimport %s\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\n\n' % ('PiecePV1' if P is E8 else 'PieceHV1', cmod)
    o += '/-! # %s (%s): six kills of %d tubes of %s (%s, on pieces where needed); per tube\nnamespace %s.<tag>N<node> with k6 and, standard chart, facts.  Standard axioms only. -/\n\n' % (module, HEAD[edition], len(blocks), cmod, PAIR[edition], ns)
    return o + 'namespace %s\n\n' % ns + P.OPEN + ''.join(blocks) + 'end %s\n\n' % ns + ''.join('#print axioms %s.%s\n' % (ns, p) for p in prints)
