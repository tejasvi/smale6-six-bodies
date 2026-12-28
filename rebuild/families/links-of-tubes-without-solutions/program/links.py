#!/usr/bin/env python3
"""links.py MODULE OUT      writes the Lean text of one module EKPL.<SET>.L<nnnn> to OUT/EKPL/<SET>/L<nnnn>.lean
links.py --all OUT      writes all modules named in data/names.txt.zst
links.py --sums         writes nothing, prints  module TAB SHA-256 of the text  for all of them
links.py --list         prints the names

Needs Python 3.8 or later and the program zstd.  Reads only the folder data/ beside this program.

data/<SET>.tsv.zst      one table a set.  First line:  form TAB rows a module.  Then one line a tube, six fields with TAB between them:
    number of the row | kind of the tube (A, B, C, D1, D2) | sign (1 or -1) | module of the tube | name of its record there | module of the certificate
A module EKPL.<SET>.L<nnnn> takes the rows  nnnn * (rows a module)  and the following ones.

form    which check the certificate uses, and so which lemma turns it into the statement about the tube:
    sizes     masses and sizes                       (library module EKPS.LinkV1)
    windowB   the same with a window, kind B         (EKPW.LinkW1)
    phase1, phase2, phase3   masses, sizes and phase (APH.LinkV1, APK.LinkV1, APH.LinkV2)
"""
import hashlib
import multiprocessing
import os
import subprocess
import sys

DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
KIND = {('A', '1'): ('.A', 'A'), ('B', '1'): ('.B', 'B'), ('C', '1'): ('(.C true)', 'Cp'), ('C', '-1'): ('(.C false)', 'Cm'), ('D2', '1'): ('(.D2 true)', 'D2p'), ('D2', '-1'): ('(.D2 false)', 'D2m'),
        ('D1', '1'): ('(.D1 true)', 'D1p'), ('D1', '-1'): ('(.D1 false)', 'D1m')}
# the heads stand inside the compiled files, therefore they are kept word for word
HEAD = '/-! written by ekChart1 coreA/pole/linkgen.py: curve I, uncut tubes of t11b2b that are dead by the masses%s, both lifts (%s), as Q12F.TubeKillK at the constants of the tubes -/'
SIZES = HEAD % (' and by sizes', 'EKPS.chk')
PHASE = HEAD % (', sizes and phase', 'APH.chkQ, anyTwin1')
FORM = {'sizes': (['EKPS.LinkV1'], 'EKPS.Link.tubeKillK_of', SIZES), 'windowB': (['EKPS.LinkV1', 'EKPW.LinkW1'], 'EKPW.Link.tubeKillK_of_W', SIZES), 'phase1': (['APH.LinkV1'], 'APH.Link.tubeKillK_of_Q', PHASE),
        'phase2': (['APK.LinkV1'], 'APK.Link.tubeKillK_of_Q', PHASE), 'phase3': (['APH.LinkV2'], 'APH.LinkP.tubeKillK_of_P', PHASE)}


def unpack(name):
    return subprocess.run(['zstd', '-dcq', '--', os.path.join(DATA, name)], check=True, stdout=subprocess.PIPE).stdout.decode()


def table(name):
    lines = unpack(name + '.tsv.zst').splitlines()
    form, per = lines[0].split('\t')
    return form, int(per), [l.split('\t') for l in lines[1:]]


def text(module, form, rows):
    imports, lemma, head = FORM[form]
    imports = set(imports)
    body, axioms = [], []
    for number, kind, sign, tube, record, cert in rows:
        imports |= {tube, cert}
        k, s = KIND[(kind, sign)]
        c = tube + '.' + record
        q = cert + '.r' + number
        p = 'r' + number
        body += ['def %s_T : RecD := ⟨%s_pc, %s_h, %s_rR, %s_rI, %s.wd, %s.cen⟩' % (p, c, c, c, c, q, q),
                 'theorem %s_rec : recOK K9 K6 ts6 %s_nw.1 %s_T = true := by decide +kernel' % (p, c, p),
                 'theorem %s_agr : EKPS.Link.agr %s_T %s = true := by decide +kernel' % (p, p, q),
                 'theorem %s_killK : Q12F.TubeKillK K9 K6 %s prog%s out%s %s_pc %s_h %s_rR %s_rI %s_nw.1 :=' % (p, k, s, s, c, c, c, c, c),
                 '  %s (T := %s_T) %s_rec rfl %s_agr %s.c%s' % (lemma, p, p, p, cert, number), '']
        axioms.append('#print axioms %s.%s_killK' % (module, p))
    top = ['import %s' % x for x in sorted(imports)] + ['', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '', head, '', 'namespace %s' % module, '',
                                                       'noncomputable section', '', 'open MixTM5 MixTMKitsW192 P55E Q12R', '']
    return '\n'.join(top + body + ['end', '', 'end %s' % module, ''] + axioms) + '\n'


def split(module):
    parts = module.split('.')
    if len(parts) != 3 or parts[0] != 'EKPL' or not parts[2].startswith('L') or not os.path.exists(os.path.join(DATA, parts[1] + '.tsv.zst')):
        sys.exit('not a module of this folder: ' + module)
    return parts[1], int(parts[2][1:])


def job(a):
    name, modules, out = a
    form, per, rows = table(name)
    res = []
    for m in modules:
        i = split(m)[1]
        x = text(m, form, rows[i * per:(i + 1) * per])
        if out is None:
            res.append(m + '\t' + hashlib.sha256(x.encode()).hexdigest())
        else:
            p = os.path.join(out, m.replace('.', '/') + '.lean')
            os.makedirs(os.path.dirname(p), exist_ok=True)
            with open(p, 'w', encoding='utf-8') as f:
                f.write(x)
    return res


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    what = sys.argv[1]
    if what not in ('--all', '--sums', '--list'):
        job((split(what)[0], [what], sys.argv[2]))
        return
    names = unpack('names.txt.zst').split()
    if what == '--list':
        print('\n'.join(names))
        return
    sets = {}
    for m in names:
        sets.setdefault(m.split('.')[1], []).append(m)
    out = sys.argv[2] if what == '--all' else None
    with multiprocessing.Pool(min(8, os.cpu_count() or 1)) as pool:
        for res in pool.imap(job, [(n, sets[n], out) for n in sets]):
            if res:
                print('\n'.join(res))


if __name__ == '__main__':
    main()
