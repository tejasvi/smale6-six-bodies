"""separate.py: the closing file MMS_<tag> of a tile and, for large tiles, its pieces MMU_<tag>_Y<i>: all discs of the solutions over a cell lie apart from each other, so the cell holds no further point.
The separation tree is made from the plan tree and from the discs that the text writer has stored (units_<tag>.json.gz). Large files were cut into pieces for several processors; the number of processors is not stored,
so the usual numbers are tried until the texts have the check sums of the record."""
import glob, hashlib, json, os, re, shutil, subprocess, sys
from finish import HERE, environment
SEP, FORMS = HERE + '/separation', HERE + '/forms'
sha16 = lambda b: hashlib.sha256(b).hexdigest()[:16]
LANES = [16, 8, 24, 12, 32, 20, 4, 6, 10, 14, 40, 48, 30, 36, 28, 18, 22, 26, 44, 56, 60, 64, 72, 80, 88, 96, 100, 112, 120, 128, 2, 3, 5, 7, 9, 160, 180, 200, 240, 300]


def separate(rec, rawdir, treefile, work, log):
    t = rec['tag']; want = {m: k for m, k in rec['want'].items() if m == 'MMS_' + t or re.match(r'MMU_%s_Y\d+$' % re.escape(t), m)}
    if not want: return {}
    ny = sum('_Y' in m for m in want); D = work + '/separation'; os.makedirs(D, exist_ok=True); best = {}
    run = lambda *c: subprocess.run([sys.executable, '-I', *c], capture_output=True, text=True, env=environment(1))

    def check(files):
        g = {}
        for m, f in files.items():
            if m in want and os.path.exists(f):
                b = open(f, 'rb').read()
                if sha16(b) == want[m]: g[m] = b
        return g

    def quick(files):                                        # the later form of the separation steps
        L = [f for f in files.values() if os.path.exists(f)]; run(FORMS + '/conv_sep_v2.py', *L); return check(files)
    late, early = ['v25', 'v24', 'v23', 'v22', 'v21', 'v20'], t.startswith('k')
    for gen in ['mm_septree_%s.py' % v for v in late if early] + ['mm_septree_v19g9.py', 'mm_septree_m4.py', 'mm_septree_v19g7.py', 'mm_septree_v19g6.py', 'mm_septree_v19g.py', 'mm_septree_m9.py', 'mm_septree_m8.py', 'mm_septree_m5.py', 'mm_septree_m2.py'] + ['mm_septree_%s.py' % v for v in late if not early]:
        o = '%s/%s' % (D, gen[:-3]); os.makedirs(o, exist_ok=True); e = dict(environment(1), SEPARATION_LIB=SEP)
        r = subprocess.run([sys.executable, '%s/%s' % (SEP, gen), o, t, '%s:%s:%s' % (treefile, rawdir, t)] + rec.get('separation', []), capture_output=True, text=True, env=e); f = '%s/MMS_%s.lean' % (o, t)
        if not os.path.exists(f): log('%s: %s' % (gen, (r.stdout + r.stderr).strip().split('\n')[-1][:200])); continue
        run(FORMS + '/to_m_v1.py', FORMS + '/NAMES_M_v1.tsv', f); whole = open(f, 'rb').read(); g = check({'MMS_' + t: f})
        if not ny:
            if not g: g = quick({'MMS_' + t: f})
            best = max(best, g, key=len)
            if len(best) == len(want): break
            continue
        for cut in ('sepsplit_v5.py', 'sepsplit_v2.py', 'sepsplit_v1.py'):
            for n in ['a%d' % j for j in LANES] + [str(ny)]:
                p = '%s/cut' % o; shutil.rmtree(p, ignore_errors=True); os.makedirs(p); open(f, 'wb').write(whole)
                for x in glob.glob(rawdir + '/MMU_%s_T*.lean' % t): os.symlink(x, p + '/' + os.path.basename(x))
                run('%s/%s' % (SEP, cut), f, t, n, p); y = {os.path.basename(x)[:-5]: x for x in glob.glob('%s/MMU_%s_Y*.lean' % (p, t))}
                if len(y) != ny: continue
                x = '%s/MMS_%s.split.lean' % (p, t); y['MMS_' + t] = x; g = check(y)
                if len(g) < len(want): g = max(g, quick(y), key=len)
                if len(g) > len(best): best = g; log('separation %s, %s %s: %d of %d' % (gen, cut, n, len(g), len(want)))
                if len(best) == len(want): break
            if len(best) == len(want): break
        if len(best) == len(want): break
    log('closing file and pieces %d of %d' % (len(best), len(want))); shutil.rmtree(D, ignore_errors=True); return best
