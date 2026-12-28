"""texts.py: all Lean texts of one root from its line in the table (rows.line_in)."""
import boxes
import f_kill
import f_text
import fq_text
import split


def leaf_boxes(o, NG):
    """six whole numbers a leaf: the box in the parameters of the chart"""
    N, g = NG[o['r']['tag']]
    b = {}
    for i, (lo, hi) in boxes.spans(o['r']['tree'], *o['cell']).items():
        if i not in o['box']:
            x = boxes.chart_box(N, g, lo, hi)
            b[i] = x[0] + x[1]
    b.update(o['box'])
    return b


def texts(o, NG, certs=None, want=None):
    """yields (module, text); certs: function (LK entry, boxes of its leaves) -> [(W, P)], None leaves the certificate files out; want: only these modules"""
    r, S, ch = o['r'], 'S' in o, 'WDL1.PC.Ch.' + o['r']['tag']
    F = fq_text if S else f_text
    ok = (lambda m: True) if want is None else (lambda m: m in want)
    if ok(o['rs']):
        yield o['rs'], F.text_RS(o['rs'], o['rect']) if S else F.text_RS(o['rs'], o['rect'], o['plain'])
    b = None
    for q in o['files']:
        if ok(q['l']) or certs and ok(q['lk']):
            b = b or leaf_boxes(o, NG)
        pf = any(q['M'])
        if certs and ok(q['lk']):
            c = certs(q, [b[i] for i in q['leaves']])
            if c is not None:                                # None: the table does not have them
                a = (q['lk'], ch, q['elk'], pf, [w for w, p in c], q['M'] if pf else None, [p for w, p in c], q['order'])
                yield q['lk'], F.text_LK(*a) if S else F.text_LK(*a, q['wide'])
        if ok(q['l']):
            x = [b[i] for i in q['leaves']]
            yield q['l'], F.text_L(q['l'], q['lk'], o['rs'], ch, r['cp'], r['K'], r['sgn'], q['el'], pf, x) if S else F.text_L(q['l'], q['lk'], o['rs'], 'WDL1.PC', r['tag'], r['T'], r['sg'], q['el'], pf, x)
    if r.get('split'):                                       # a large tree: frame, data part and proof parts of the tree and of its kill file
        if want is None or any('_'.join(m.rsplit('.', 1)[1].split('_')[:4]) == o['name'].rsplit('.', 1)[1] for m in want):
            t, done = fq_text.text_Rt(o['name'], r), set()
            for k in o['kills'] or [None]:
                u = split.split(o['name'], t, k and k['mod'], k and fq_text.text_Kt(k['mod'], r, k, f_kill.text_Kt), r['split'])
                for m, x in u.items():
                    if m not in done and ok(m):
                        yield m, x
                    done.add(m)
        return
    if ok(o['name']):
        t = F.text_Rt(o['name'], r)
        yield o['name'], f_kill.big_root(t) if r.get('big') and not S else t
    for k in o['kills']:
        if ok(k['mod']):
            yield k['mod'], fq_text.text_Kt(k['mod'], r, k, f_kill.text_Kt) if S else f_kill.text_Kt(k['mod'], r, k)
