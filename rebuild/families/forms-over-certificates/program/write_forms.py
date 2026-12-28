"""write_forms.py MODULE OUT TEXTS [LISTS]: writes the Lean text of one module of the families LinCore, QuaCore, ChartCore, PaiCore to OUT/<MODULE>.lean.
LISTS (default: ../data) holds for every module the certificates that it covers; TEXTS holds the Lean texts of these certificates (A/B/C.lean for the module A.B.C);
several folders with : between them are searched in this order. A certificate whose text is not there is named, and the program ends with code 3.
All numbers of the text are computed from the certificates' own numbers with whole numbers only; nothing is searched and nothing is rounded by the processor."""
import sys, os, re, glob, subprocess
D = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [D]
class NoText(Exception): pass
def span(s): return [y for r in s.split(',') for y in range(int(r.split('-')[0]), int(r.split('-')[-1]) + 1)]
def groups(mod, lists):
    for f in sorted(glob.glob(os.path.join(lists, '*.tsv*'))):
        p = subprocess.Popen(['zstd', '-dcqf', '--long=27', f] if f.endswith('.zst') else ['cat', f], stdout=subprocess.PIPE, text=True)
        for l in p.stdout:
            if l.startswith(mod + '\t'):
                p.kill(); p.wait(); return [(g.rsplit(':', 1)[0], span(g.rsplit(':', 1)[1])) for g in l.rstrip('\n').split('\t')[1].split(';')]
        p.wait()
    raise SystemExit('no list names the module ' + mod)
def text(mod, G, texts):
    def path(m):
        for d in texts.split(':'):
            p = os.path.join(d, m.replace('.', '/') + '.lean')
            if os.path.exists(p): return p
        raise NoText(m)
    fam = re.match(r'[A-Za-z]+', mod).group(0)
    if fam in ('LinCore', 'QuaCore'):
        L = __import__('affine_forms' if fam == 'LinCore' else 'quadratic_forms'); one = L.lin_cd if fam == 'LinCore' else L.qua_cd
        return L.group_text(mod, [(m, [one(path(m), 'c%d' % c) for c in C]) for m, C in G])
    if fam == 'ChartCore':
        import chart_forms as CL
        return CL.chart_group_text(mod, [(m, [CL.chart_cd(path(m), 'c%d' % c) for c in C]) for m, C in G])
    if fam == 'PaiCore':
        import pair_forms as PF
        return PF.group_text(mod, G, path)
    raise SystemExit('no family of this program: ' + mod)
if __name__ == '__main__':
    mod, out, texts = sys.argv[1:4]; lists = sys.argv[4] if len(sys.argv) > 4 else os.path.join(D, '..', 'data')
    try: s = text(mod, groups(mod, lists), texts)
    except NoText as e: print('the text of this module is needed and not there:', e, file=sys.stderr); raise SystemExit(3)
    p = os.path.join(out, mod.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(p), exist_ok=True); open(p, 'w').write(s)
