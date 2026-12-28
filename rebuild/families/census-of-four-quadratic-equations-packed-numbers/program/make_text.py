"""make_text.py MODULE OUT: writes OUT/<path of the module>.lean, the text that was proved.
make_text.py all OUT [LANES]: all of them, LANES at a time.   make_text.py names: the names of all modules.

CN1P.L.<group>_<nnnn>: up to 100 certificates, the numbers of each computed again from its class and its box (certificate.py).
CN1P.C.<group>_<nnn>: up to 50 cells; for each class the certificates of its boxes put together along the tree of halvings (table.py)."""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import table

HEAD = ['', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '']
#          coefficients in the statements, the same as constants of the check, the lemma that they agree
WORDS = {'1w': ('1 om', 'cOne cOm', 'hAB_1w'), 'w1': ('om 1', 'cOm cOne', 'hAB_w1'), 'ww': ('om om', 'cOm cOm', 'hAB_ww'), 'ww2': ('om (om ^ 2)', 'cOm cOm2', 'hAB_ww2')}


def box(lo, hi):
    return ' '.join('(%d) (%d)' % x for x in zip(lo, hi))


def light(module, group, number):
    import certificate
    items = [x for i, x in enumerate(table.certificates(table.group(group))) if i // 100 == number]
    text = ['import U0WS.CertP'] + HEAD + ['namespace ' + module, '', 'open P1CN.B4 P1CN.B4.Cert HA1.GK U0WS.CP', '']
    for name, c, lo, hi in items:
        text += ['noncomputable def %s_P : List Nat := [%s]' % (name, ', '.join(map(str, certificate.numbers(c, lo, hi)))),
                 'theorem %s_ok : certP %s %s %s_P = true := by decide +kernel' % (name, WORDS[c][1], box(lo, hi), name), '']
    return text + ['end ' + module, ''] + ['#print axioms %s.%s_ok' % (module, x[0]) for x in items]


def cells(module, group, number):
    all_cells = table.group(group)
    here = all_cells[50 * number:50 * number + 50]
    if not here:
        raise SystemExit('no such module: ' + module)
    where = {x[0]: 'CN1P.L.%s_%04d' % (group, i // 100) for i, x in enumerate(table.certificates(all_cells))}
    imports = sorted({where[x[0]] for x in table.certificates(here)})
    text = ['import U0WS.CensOff'] + ['import ' + m for m in imports] + HEAD + ['namespace ' + module, '', 'open P1CN.B4 P1CN.B4.Cert HA1.GK P1CN2B3 U0WS.Cens U0WS.CP U0WS.CO', '']
    axioms = []
    for cell in here:
        for c, tree in cell.trees:
            ab, constants, lemma = WORDS[c]
            line = '(Or.inr ⟨by decide +kernel, rfl, rfl⟩)' if c == 'ww2' else '(Or.inl (by decide +kernel))'
            count = [0]

            def proof(t):
                if t[0] == 'S':
                    return '(spl%d (%d) %s %s)' % (t[1], t[2], proof(t[3]), proof(t[4]))
                name = 'p%s_%s_%d' % (cell.number, c, count[0])
                count[0] += 1
                name = where[name] + '.' + name
                return '(leaf %s %s %s %s %s_P %s_ok %s (by decide +kernel))' % (ab, constants, lemma, box(t[1], t[2]), name, name, line)
            term = proof(tree)
            text += ['/-- root %s #0, class %s, %d certificates, 0 open boxes -/' % (cell.root, c, count[0]), 'theorem c%s_%s : Off none %s %s [] :=' % (cell.number, c, ab, box(cell.lo, cell.hi)), '  ' + term, '']
            axioms.append('#print axioms %s.c%s_%s' % (module, cell.number, c))
    return text + ['end ' + module, ''] + axioms


def main(module, folder):
    """the text is written under a name of its own beside its place and put there in one step"""
    q = re.match(r'CN1P\.([LC])\.(\w+)_(\d+)$', module)
    if not q:
        raise SystemExit('no such module: ' + module)
    text = (light if q[1] == 'L' else cells)(module, q[2], int(q[3]))
    if len(text) < 14:
        raise SystemExit('no such module: ' + module)
    out = os.path.join(folder, module.replace('.', '/') + '.lean')
    os.makedirs(os.path.dirname(out), exist_ok=True)
    part = '%s.part%d' % (out, os.getpid())
    with open(part, 'w', encoding='utf-8') as f:
        f.write('\n'.join(text) + '\n')
    os.replace(part, out)


def one(job):
    try:
        main(*job)
    except Exception as e:
        return '%s: %s' % (job[0], e)


if __name__ == '__main__':
    if sys.argv[1:] == ['names']:
        print('\n'.join(table.names()))
    elif sys.argv[1] == 'all':
        import multiprocessing
        todo = [(m, sys.argv[2]) for m in table.names()]
        with multiprocessing.Pool(int(sys.argv[3]) if len(sys.argv) > 3 else 1) as pool:
            wrong = [r for r in pool.imap_unordered(one, todo) if r]
        print('\n'.join(wrong + ['%d of %d texts written' % (len(todo) - len(wrong), len(todo))]))
        sys.exit(1 if wrong else 0)
    else:
        main(*sys.argv[1:3])
