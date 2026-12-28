# chunk_text.py: the text of one file, out of the name of its module, its tree and the packed numbers
# A tree is a nested tuple: ('O',) outside, ('L',) left over, ('S', number, roots) sheet leaf, ('P', a, b, c, d) four quarters.
import re

HEAD = 'set_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'
NAME = re.compile(r'HS2Ch([A-Z][A-Za-z0-9]*?)(tt|tf|ft|ff)(\d{3})(?:_([0-3]+))?$')
QUARTERS = (('false', 'false'), ('false', 'true'), ('true', 'false'), ('true', 'true'))
OUTER = ('List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (%s))))))',
         'List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr (%s))))))',
         'List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr (%s))))',
         'List.mem_append.2 (Or.inr (%s))')


def split_name(module):
    m = NAME.match(module)
    if not m:
        raise ValueError('no chunk module: ' + module)
    return m.group(1), m.group(2), int(m.group(3)), m.group(4) or ''


def integer(x):
    return '(Int.ofNat (nat_lit %d))' % x if x >= 0 else '(Int.negSucc (nat_lit %d))' % (-x - 1)


def pair(a):
    return '(⟨%s, %s⟩ : GZ)' % (integer(a[0]), integer(a[1]))


def root_entry(r):
    j, k, radius, lift, steps = r
    return '(⟨%d, %d, %d, %d, [%s]⟩ : REnt2)' % (j, k, radius, lift, ', '.join(
        '(⟨%d, %s, %s, %d, %d⟩ : NStep)' % (p, pair(t), pair(q), a, b) for p, t, q, a, b in steps))


def literal(t):
    if t[0] == 'O':
        return 'TT2.out'
    if t[0] == 'L':
        return 'TT2.left'
    if t[0] == 'S':
        if t[2]:
            return '(TT2.shr (nat_lit %s) [%s])' % (t[1], ', '.join(root_entry(r) for r in t[2]))
        return '(TT2.sh (nat_lit %s))' % t[1]
    return '(TT2.sp %s %s %s %s)' % tuple(literal(c) for c in t[1:])


def leaf_count(t):
    return 1 if t[0] != 'P' else sum(leaf_count(c) for c in t[1:])


def square(c, w, i):
    a, b = QUARTERS[i]
    return 'chC %s %s %s %s' % ('(' + c + ')' if c.startswith('chC') else c, w, a, b), '(%s / 2)' % w


def text(module, constants, noncomputable, tree=None, most=1):
    """constants = (a, b, c, d): the base point X2 = a/b, X3 = c/d; tree None: the file that joins its four quarters"""
    L, var, k, path = split_name(module)
    s2, s3 = ('true' if v == 't' else 'false' for v in var)
    a, b, c_, d = constants
    ct = '48 ((%d : ℝ) / %d) ((%d : ℝ) / %d) k2_%s k2p_%s k3_%s k3p_%s %s %s boxes%s' % (a, b, c_, d, L, L, L, L, s2, s3, L)
    check = 'checkTT6 48 (K%s %s %s) kap_%s_48 kapE_%s_48 c4x2_%s_48 c4x2E_%s_48 (14143 / 10000) (CS_%s %s %s) %s %s boxes%s ZE48' % (
        L, s2, s3, L, L, L, L, L, s2, s3, s2, s3, L)
    define = 'noncomputable def' if noncomputable else 'def'
    c, w = '⟨0, 0⟩', '(3 * 2 ^ 47)'
    for l in range(3, -1, -1):
        c, w = square(c, w, 2 * (k >> 4 + l & 1) + (k >> l & 1))
    for i in path:
        c, w = square(c, w, int(i))
    name = 'T_%s_%s_4_%d' % (L, var, k) + ('_' + path if path else '')
    top = '(hl : ∀ b ∈ leftsTT2 (%s) (%s) %s, CovT %s b.1 b.2) :\n    CovT %s (%s) (%s) :=\n  %s\n\nend HS2\n'
    if tree is None:
        kids = [module + ('' if path else '_') + str(i) for i in range(4)]
        names = [name + ('' if path else '_') + str(i) for i in range(4)]
        body = '(covT_split %s (%s) (%s) (by decide)\n    %s\n    %s\n    %s\n    %s)' % ((ct, c, w) + tuple(
            '(cov_%s (fun bb hb => hl bb (%s)))' % (names[i], OUTER[i] % 'hb') for i in range(4)))
        return (''.join('import %s\n' % m for m in kids) + '\n' + HEAD +
                '/-! %s (hpSeam2, sheet_chunk_emit_v9): assembly of the four parts of seed %s variant %s sub-box %d path %s. -/\n\n' % (module, L, var, k, path or '-') +
                'noncomputable section\n\nnamespace HS2\nopen HS1U HS1\n\n' +
                '%s %s : TT2 :=\n  (TT2.sp %s %s %s %s)\n\n' % ((define, name) + tuple(names)) +
                'theorem cov_%s ' % name + top % (c, w, name, ct, ct, c, w, body))
    parts = []

    def walk(t, c, w, wrap):
        if t[0] == 'P' and leaf_count(t) > most:
            terms = [walk(t[1 + i], *square(c, w, i), wrap % OUTER[i]) for i in range(4)]
            return ('(TT2.sp %s %s %s %s)' % tuple(x[0] for x in terms),
                    '(covT_split %s (%s) (%s) (by decide)\n    %s\n    %s\n    %s\n    %s)' % ((ct, c, w) + tuple(x[1] for x in terms)))
        n = '%s_c%d' % (name, len(parts))
        parts.append('%s %s : TT2 :=\n  %s\n\ntheorem chk_%s : %s\n    (%s) (%s) %s = true := by decide +kernel\n' % (define, n, literal(t), n, check, c, w, n))
        return n, '(chunkCov6_%s %s %s %s (%s) (%s) chk_%s (fun bb hb => hl bb (%s)))' % (L, s2, s3, n, c, w, n, wrap % 'hb')
    term, proof = walk(tree, c, w, '%s')
    return ('import HS2%sCert3V1\n\n' % L + HEAD +
            '/-! %s (hpSeam2, sheet_chunk_emit_v9): seed %s variant %s sub-box %d path %s, %d leaves in %d decides. -/\n\n' % (
                module, L, var, k, path or '-', leaf_count(tree), len(parts)) +
            'noncomputable section\n\nnamespace HS2\nopen HS1U HS1\n\n' + ''.join(p + '\n' for p in parts) +
            '%s %s : TT2 :=\n  %s\n\n' % (define, name, term) +
            'theorem cov_%s ' % name + top % (c, w, name, ct, ct, c, w, proof))
