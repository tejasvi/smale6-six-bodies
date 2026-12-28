"""One link file of the family MF2M: for up to a few dozen tubes the statement that the tube is dead, at the constants of its own file, from the kill of its record.  rows(text) and text(rows) are inverse to each other."""
import re
FORMS = dict(k=('MF2M.BoxV3', 'tubes of t11b2b of kind D1 minus that are dead by the leaf MF2M (`MF2M.V3.chk3`), as `Q12F.TubeKillK` at the constants of the tubes', 'killK', 'Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m', 'MF2M.V3.tubeKillK_of3'),
             o=('MF2M.LinkV1', 'tubes of t11b2b of kind D1 minus that are dead by the leaf MF2M (`MF2M.chkH`), as `Q12F.TubeKillK` at the constants of the tubes', 'killK', 'Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m', 'MF2M.tubeKillK_ofH'),
             b=('MF2M.BoxV3', 'small slanted tubes of t11b2b of kind D1 minus that are dead by the leaf MF2M.BoxV3, as `R3SL.TubeKillBdK` at the constants of the tubes', 'killBdK', 'R3SL.TubeKillBdK K9 K6 (.D1 false) progD1m outD1m', 'MF2M.V3.tubeKillBdK_of3'))
HEADS = ['mineFar2, 2026-12-25', 'written by y2ToffC1 with linkB.py of mineFar2, 2026-12-25']        # the words in the first comment of a file; Lean stores that comment
H = re.compile(r'^/-! MF2M\.(\w+)\.(\w+) \((.*); input 3, curve I\): (.*) -/$', re.M); D = re.compile(r'^def (\S+)_T : RecD := ⟨(\S+)_pc, \S+, \S+, \S+, (\S+)\.r(\d+)\.wd, \S+⟩$', re.M)
def own(f, o): return {FORMS[f][0]} | {c.rsplit('.', 1)[0] for _, c, _, _ in o} | {k for _, _, k, _ in o}
def rows(t):
    """(package, file, form, head, [(name, tube, kill file, number of the record there)], further imports)"""
    pk, fn, hd, w = H.search(t).groups(); f = next(k for k, v in FORMS.items() if v[1] == w and 'import %s\n' % v[0] in t); o = [(a, b, c, int(d)) for a, b, c, d in D.findall(t)]; return pk, fn, f, hd, o, sorted(set(re.findall(r'^import (\S+)$', t, re.M)) - {'P55E.ProgsV2'} - own(f, o))
def text(pk, fn, f, hd, o, more=()):
    lib, words, th, ty, lem = FORMS[f]; me = 'MF2M.%s.%s' % (pk, fn); im = own(f, o) | set(more); B, ax = [], []
    for p, c, K, r in o:
        q = '%s.r%d' % (K, r); d = ' %s.d%d' % (K, r) if f == 'b' else ''
        B += ['def %s_T : RecD := ⟨%s_pc, %s_h, %s_rR, %s_rI, %s.wd, %s.cen⟩' % (p, c, c, c, c, q, q), 'theorem %s_rec : recOK K9 K6 ts6 %s_nw.1 %s_T = true := by decide +kernel' % (p, c, p), 'theorem %s_agr : EKPS.Link.agr %s_T %s = true := by decide +kernel' % (p, p, q),
              'theorem %s_%s : %s%s %s_pc %s_h %s_rR %s_rI %s_nw.1 :=' % (p, th, ty, d, c, c, c, c, c), '  %s (T := %s_T) %s_rec %s_agr %s_ok' % (lem, p, p, p, q), '']; ax.append('#print axioms %s.%s_%s' % (me, p, th))
    h = (['import P55E.ProgsV2'] if f == 'b' else []) + ['import %s' % x for x in sorted(im)] + ['', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '', '/-! %s (%s; input 3, curve I): %s -/' % (me, hd, words), '', 'namespace %s' % me, '', 'noncomputable section', '', 'open MixTM5 MixTMKitsW192 P55E Q12R', '']
    return '\n'.join(h + B + ['end', '', 'end %s' % me, ''] + ax) + '\n'
