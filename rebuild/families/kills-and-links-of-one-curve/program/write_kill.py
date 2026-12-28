"""write_kill.py MODULE OUT : writes one kill file (K..) or link file (L..) of the family MF2M to OUT/<path>.lean, byte for byte as it was compiled.
A kill file repeats the digits of its tubes; the program 'tubes' computes them from the tables of the tubes.
TUBES names the compiled program, DIRECTIONS the unpacked table of directions (make.sh sets both)."""
import os, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data'); sys.path.insert(0, HERE); sys.dont_write_bytecode = True
import kill_text, link_text


def unpack(f): return subprocess.run(['zstd', '-dcq', '--long=27', f], stdout=subprocess.PIPE, check=True).stdout
def lines(kind, pk):
    f = os.path.join(DATA, kind, pk + '.tsv.zst')
    if not os.path.exists(f): sys.exit('no such package: ' + pk)
    return unpack(f).decode().split('\n')[:-1]


def tubes(module):
    """name of a tube -> (centre, half widths, the eight centre polynomials), for all tubes of one tube file"""
    fam, group, _ = module.split('.', 2); t = unpack(os.path.join(DATA, 'tubes', fam, group + '.tsv.zst')); plain = lambda s: ', '.join(x.strip('()') for x in s.strip('[]').split(', '))
    o = subprocess.run([os.environ['TUBES'], os.path.join(DATA, 'tubes', 'forms.txt'), os.environ['DIRECTIONS'], 'digits', module], input=t, stdout=subprocess.PIPE, check=True).stdout.decode()
    return {name: (plain(pc), plain(h), cen) for name, pc, h, cen in (l.split('\t') for l in o.split('\n')[:-1])}


def link_file(pk, fn, R):
    more = ()
    for a in R: more = a[7].split() if len(a) > 7 and a[7] else more
    return link_text.text(pk, fn, R[-1][1], link_text.HEADS[int(R[-1][2])], [(a[3], a[4], a[5], int(a[6])) for a in R], more)


def kill_file(pk, fn, R, known=None):
    o = []; T = {} if known is None else known
    for _, head, n, tube, rad, tree, direction in R:
        if '|' in tube: pc, h, cen = tube.split('|')
        else:
            m, name = tube.rsplit('.', 1)
            if m not in T: T[m] = tubes(m)
            pc, h, cen = T[m][name]
        o.append(dict(n=int(n), pc=pc, h=h, rad=rad, rad2=rad, wd=80, cen=cen, tree=tree, dir=direction or None))
    return kill_text.text(pk, fn, kill_text.HEADS[int(R[0][1])], o)


if __name__ == '__main__':
    if len(sys.argv) != 3 or sys.argv[1].count('.') != 2: sys.exit(__doc__)
    module, out = sys.argv[1:3]; fam, pk, fn = module.split('.'); k = fn[:1] == 'K'
    if fam != 'MF2M' or fn[:1] not in ('K', 'L'): sys.exit('no such module: ' + module)
    R = [a for a in (l.split('\t') for l in lines('kills' if k else 'links', pk)) if a[0] == fn]
    if not R: sys.exit('no such module: ' + module)
    t = (kill_file if k else link_file)(pk, fn, R)
    f = os.path.join(out, *module.split('.')) + '.lean'; os.makedirs(os.path.dirname(f), exist_ok=True); p = '%s.part%d' % (f, os.getpid()); open(p, 'w').write(t); os.replace(p, f)      # whole or not at all
