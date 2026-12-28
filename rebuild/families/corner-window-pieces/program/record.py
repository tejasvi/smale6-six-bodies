"""record.py: all numbers of one record (one box, root 1, root 2 or both): start values of the families, then the tubes.
make(row, procs, work) runs the four programs one after the other and gives back what tubes.py wrote."""
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
KINDS = os.path.join(os.path.dirname(HERE), 'data', 'kinds')
NUMBER = 'XEL:11,XEC:12,XL:13,XC:14,XLL:15,XBL:16,XBC:17,XLV:18,PHW3:5'
# the order in which the tests that exclude a zero are tried: the first that holds is written down
ORDER = 'Kgt,Kgt2,T3re,T2,S,T3ab,kHd,T2a,T2ac,T2c,T2cc,Kgt1,T3ab2,KillK2,SVim,SVimc,SVre,SRim,SRimc,KillK7'
ORDER_WINDOW = 'Kgt,Kgt2,T3re,T2a,T2ac,T2,S,T3ab,kHd,T2c,T2cc,Kgt1,SVim,SVimc,SVre,KillK2,T3ab2,KillK7'
ORDER_WINDOW_3 = 'Kgt,Kgt2,T3re,T2a,T2ac,T2,S,T3ab,kHd,T2c,T2cc,Kgt1,SVim,SVimc,SVre,KillK2,PHW3,PHW3r,T3ab2,KillK7'
ORDER_SHORT = 'XEL=T3re,T2a,T2ac;XBL=T3re,T2a,T2ac'


def kernels(form):
    """The last digits of a floating point product depend on the processor. The records were made on processors with 512 bit instructions
    and on older ones with 256 bit; this chooses the same routines of OpenBLAS and numpy. What is set outside already stays."""
    try:
        with open('/proc/cpuinfo') as f:
            wide = 'avx512f' in f.read()
    except OSError:
        wide = False
    env = dict(OPENBLAS_CORETYPE='SkylakeX') if form == '512' and wide else {}
    if form == '256':
        env = dict(OPENBLAS_CORETYPE='Haswell', OPENBLAS_L2_SIZE='512')
        if wide:
            env['NPY_DISABLE_CPU_FEATURES'] = 'X86_V4 AVX512_ICL AVX512_SPR'
    return {k: v for k, v in env.items() if k not in os.environ}


def doubts(form):
    """Why the last digits may differ on this machine from those of the published text: a list of sentences, empty when nothing is known."""
    import numpy
    out = []
    try:
        with open('/proc/cpuinfo') as f:
            wide = 'avx512f' in f.read()
    except OSError:
        wide = False
    if form == '512' and not wide:
        out.append('this record was made on a processor with AVX-512, this machine has none')
    if numpy.__version__ != '2.5.3':
        out.append('numpy %s in place of 2.5.3' % numpy.__version__)
    out += ['%s is set outside to %s' % (k, os.environ[k]) for k in ('OPENBLAS_CORETYPE', 'OPENBLAS_L2_SIZE', 'NPY_DISABLE_CPU_FEATURES') if k in os.environ]
    return out


def make(row, procs, work):
    tag, chart, c0, c1, c2, h0, h1, h2, mu, th, t, f1, f2, order, form = row
    fam = [[x for x in f.split(',') if x] for f in (f1, f2)]
    roots = ','.join(r for r, f in zip('12', fam) if f)
    third = any('PHW3' in f for f in fam)
    window = third or any('XL' in f for f in fam)
    shell = [','.join(x for x in f if x in ('XEL', 'XEC', 'XBL', 'XBC')) for f in fam]
    cross = [','.join(y for y in (x.replace('PHW3', 'XL') for x in f) if y in ('XLV', 'XC', 'XL')) for f in fam]
    base = {k: v for k, v in os.environ.items() if k in ('PATH', 'HOME', 'LANG', 'TMPDIR') or k.startswith(('OPENBLAS_', 'NPY_', 'LD_', 'PYTHON'))}
    base.update(LAB='PM', OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1', **kernels(form))

    def run(name, args, **env):
        p = subprocess.run([sys.executable, '-B', os.path.join(HERE, name)] + args, env=dict(base, **env), stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if p.returncode:
            sys.exit('%s ended with a fault for %s:\n%s' % (name, tag, p.stdout[-2000:]))

    cur = os.path.join(work, 'start0.json')
    run('seeds_band.py', [mu, th, t, cur], **(dict(SEEDDROP='1') if window else {}))
    for name, fams in (('seeds_onshell.py', shell), ('seeds_crossing.py', cross)):
        if any(fams):
            new = os.path.join(work, name[:-3] + '.json')
            run(name, [cur, new], ROOTS=roots, FAMS1=fams[0], FAMS2=fams[1])
            cur = new
    k = lambda x: os.path.join(KINDS, '%s_%s.json' % (chart, x))  # noqa: E731
    spec = ['%s:%s:%s' % (x, x, k(x)) for x in ('BA', 'BBp', 'BBm', 'BC', 'BX')]
    if chart == 'R':
        spec += ['%s:%s:%s' % (x, x, k(x)) for x in ('XBL', 'XBC')]
    elif window:
        spec += ['PHW3:XL:' + k('window_PHW3') if third else 'XL:XL:' + k('window_XL'), 'XC:XC:' + k('window_XC')]
    else:
        spec += ['%s:%s:%s' % (x, x, k(x)) for x in ('XLV', 'XC')]
    spec += ['%s:%s:%s' % (x, x, k(x)) for x in ('XEL', 'XEC')]
    env = dict(ROOTS=roots, KINDIDX=NUMBER, KILLMENU=ORDER_WINDOW_3 if third else ORDER_WINDOW if window else ORDER)
    if order == 'short':
        env['MENU_OF'] = ORDER_SHORT
    out = os.path.join(work, 'record.json')
    run('tubes.py', [k('BU'), cur, '3', c0, c1, c2, h0, h1, h2, '8', '4', '12', str(procs), out] + spec, **env)
    with open(out) as f:
        return json.load(f)
