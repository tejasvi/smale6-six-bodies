#!/usr/bin/env python3
"""make.py: writes all Lean files of one field.

A field is a box in three real parameters (s, A, Tau) with two discs for the unknowns u2 and u3. The theorem of the module
CSFRB.<field> is `ok : HasBox (LeadCoreSU 1) (PinBoxQ ..) (UDiscQ ..)`: some pieces serve the box with the root disc. The
box is cut into parts; each part is a file of its own (S0EYR.<field>_p<k>, S0EAB.<name>c<k> ..) that CSFRB.<field> imports.

usage:  make.py FIELD OUTDIR              FIELD with or without "CSFRB." in front; also the name of one part
        make.py --list                    all fields with their way

The writers are the finished ones; this program only calls them with the settings of the round in which the field was closed.
data/fields.tsv.zst, one field a line:
  field, head                                                       head = the number behind the word "root" in the comment at the top
  sl, sh, Al, Ah, Tl, Th, c2re, c2im, r2, c3re, c3im, r3            the box and the two discs, exact fractions
  way        the round in data/rounds.tsv; several with commas: they are tried in this order until one closes the field
  row        number and prefix with which the round knew the field (they stand in the names of the parts S0EAB), "-" = none
  convert    second step for the parts S0EAB: version; version+fast_v2 = all parts then in the fast form;
             version+fast_v2=c1,c4_r2,.. = only these parts (the end of the name after row and prefix; "." = no end); "-" = none
             (the way x1 always takes the newest second step)
data/rounds.tsv: way TAB writer TAB version TAB arguments TAB settings
Nothing here is needed by Lean. A planner that finds other parts gives other files S0E..; the theorem CSFRB.<field>.ok stays.
"""
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')


def table(name):
    p = os.path.join(DATA, name)
    if name.endswith('.zst'):
        t = subprocess.run(['zstd', '-dcq', p], stdout=subprocess.PIPE, check=True).stdout.decode()
    else:
        t = open(p, encoding='utf-8').read()
    return [l.split('\t') for l in t.split('\n') if l and l[0] != '#']


def helpers():
    """the small C programs that the writers start (exact integer search), built once beside their sources"""
    d = os.path.join(HERE, 'helper')
    b = os.environ.get('HELPERS') or os.path.join(tempfile.gettempdir(), 'helpers-of-boxes-%d' % os.getuid())
    os.makedirs(b, exist_ok=True)
    for h in ('ys2', 'ys8', 'msrv'):
        x = os.path.join(b, h)
        if not os.path.exists(x):
            y = '%s.%d' % (x, os.getpid())
            subprocess.run([os.environ.get('CC', 'cc'), '-O2', '-ffp-contract=off', '-o', y, os.path.join(d, h + '.c'), '-lm'], check=True)
            os.replace(y, x)
    return b


def run(cmd, cwd, env):
    r = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    last = (r.stdout.strip().split('\n') or ['-'])[-1]
    if r.returncode or not last.startswith('OK'):
        print('did not close the field: ' + last[:300])
        return ''
    print(last)
    return last


def tag(field):
    """the third planner names its parts by a sum of the name of the field"""
    return 'U' + hashlib.sha256(field.encode()).hexdigest()[:12]


def missing(d):
    """parts that a file of the field imports and that were not written: a second step that cannot read a plan leaves it out"""
    have, need = set(), set()
    for q in ('S0EYR', 'S0EAB', 'CSFRB'):
        if os.path.isdir(os.path.join(d, q)):
            for x in os.listdir(os.path.join(d, q)):
                if x.endswith('.lean'):
                    have.add(q + '.' + x[:-5])
                    with open(os.path.join(d, q, x), encoding='utf-8') as g:
                        for l in g:
                            if l.startswith(('import S0EYR.', 'import S0EAB.')):
                                need.add(l.split()[1])
                            elif l.startswith(('set_option', 'namespace', 'theorem', 'def ')):
                                break
    return sorted(need - have)


def main(a):
    if a == ['--list']:
        for f in table('fields.tsv.zst'):
            print('CSFRB.%s\t%s' % (f[0], f[14]))
        return
    if len(a) != 2:
        sys.exit(__doc__)
    want = re.sub(r'^(CSFRB|S0EYR)\.', '', a[0])
    want = re.sub(r'_p\d+(_c\d+)?$', '', want) if a[0].startswith('S0EYR.') else want
    out = os.path.abspath(a[1])
    m = a[0] if a[0].startswith(('S0EYR.', 'S0EAB.')) else 'CSFRB.' + want
    if os.path.exists(os.path.join(out, *m.split('.', 1)) + '.lean'):
        print(m + ' stands already')
        return
    if a[0].startswith('S0EAB.'):                                    # the parts S0EAB carry prefix and number of the round, not the field
        m = re.match(r'(.*?)(_?c\d+)?(_(b|r\d+|p\d+))*$', a[0][6:]).group(1)
        f = next((f for f in table('fields.tsv.zst') if (tag(f[0]) == m if f[14][0] == 'u' else ' ' in f[15] and ''.join(f[15].split(' ')[::-1]) == m)), None)
    else:
        f = next((f for f in table('fields.tsv.zst') if f[0] == want), None)
    if f is None:
        sys.exit('no such field: ' + a[0])
    rounds = {r[0]: r for r in table('rounds.tsv')}
    for way in f[14].split(','):
        if way in rounds and write(f, rounds[way], out):
            return
    sys.exit('%s: no round closed this field (%s)' % (want, f[14]))


def second(conv, src, t, stem, env):
    """the second step for the parts S0EAB: from the text of the planner to the short form; answers the folder with the result"""
    steps = conv.split('+')
    q = os.path.join(t, 'q')
    os.makedirs(q)
    c = os.path.join(HERE, 'convert')
    p = subprocess.run([sys.executable, '-I', os.path.join(c, 's0eq_prepare_%s.py' % steps[0]), src, q, '8', '1'], env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if p.returncode:
        print('the second step ended with a fault: ' + p.stdout.strip()[-300:])
        return ''
    for n, x in enumerate(steps[1:]):
        fast, _, only = x.partition('=')
        e = q
        if only:                                                     # only these parts are in that form
            e = os.path.join(t, 'e%d' % n)
            os.makedirs(os.path.join(e, 'S0EAB'))
            parts = [stem + ('' if y == '.' else y) + '.lean' for y in only.split(',')]
            for y in parts:
                shutil.move(os.path.join(q, 'S0EAB', y), os.path.join(e, 'S0EAB', y))
        subprocess.run(['bash', os.path.join(c, fast + '.sh'), e], env=env, stdout=subprocess.DEVNULL, check=True)
        if only:
            for y in parts:
                shutil.move(os.path.join(e, 'S0EAB', y), os.path.join(q, 'S0EAB', y))
    if not os.path.isdir(os.path.join(q, 'CSFRB')):
        shutil.copytree(os.path.join(src, 'CSFRB'), os.path.join(q, 'CSFRB'))
    return q


def write(f, r, out):
    writer, version, args, sets = r[1:5]
    row, conv = f[15], f[16] if r[0] != 'x1' else 'v8zz'              # the newest planner goes with the newest second step
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1', PATH=os.environ.get('PATH', '/usr/bin:/bin'))
    env.update(x.split('=', 1) for x in sets.split() if '=' in x)
    b = helpers()
    with tempfile.TemporaryDirectory() as t:
        w = shutil.copytree(os.path.join(HERE, writer), os.path.join(t, 'w'))
        i, name = row.split(' ') if row != '-' else ('0', 'x')
        line = [f[0], '-', '-', f[1], '-'] + f[2:14]
        with open(os.path.join(t, 'list.tsv'), 'w') as g:            # the writers count the rows of a list from 0
            g.write(('\t'.join(['.'] * len(line)) + '\n') * int(i) + '\t'.join(line) + '\n')
        src = os.path.join(t, 'src')
        os.makedirs(src)
        if writer.startswith('boxes'):
            for h in ('ys2', 'ys8'):
                shutil.copy2(os.path.join(b, h), w)
            ok = run([sys.executable, version + '.py', os.path.join(t, 'list.tsv'), i, src] + args.split(), w, env)
        else:
            k = os.path.join(w, version)
            for h in ('ys8', 'msrv'):
                shutil.copy2(os.path.join(b, h), os.path.join(k, 'num'))
            env.update(S0E_NUM=os.path.join(k, 'num'), XF_DIR=os.path.join(k, 'field'))
            if writer == 'cells':
                stem = tag(f[0])
                ok = run([sys.executable, '-I', os.path.join(k, 'plan.py'), os.path.join(t, 'list.tsv'), f[0], t] + args.split(), k, env)
            else:
                stem = name + i
                ok = run([sys.executable, '-I', os.path.join(k, 'plan.py'), os.path.join(t, 'list.tsv'), i, src, name] + args.split(), k, env)
            if ok and conv != '-':
                src = second(conv, src, t, stem, env)
        if not ok or not src:
            return False
        no = missing(src)
        if no:
            print('%d parts were not written: %s ..' % (len(no), ' '.join(no[:3])))
            return False
        n = 0
        for d in ('S0EYR', 'S0EAB', 'CSFRB'):
            if os.path.isdir(os.path.join(src, d)):
                os.makedirs(os.path.join(out, d), exist_ok=True)
                for x in sorted(os.listdir(os.path.join(src, d))):
                    if x.endswith('.lean'):
                        y = os.path.join(out, d, '%s.%d' % (x, os.getpid()))      # a file appears in one step: several calls may run side by side
                        shutil.copy(os.path.join(src, d, x), y)
                        os.replace(y, os.path.join(out, d, x))
                        n += 1
        print('files written', n)
        return True


if __name__ == '__main__':
    main(sys.argv[1:])
