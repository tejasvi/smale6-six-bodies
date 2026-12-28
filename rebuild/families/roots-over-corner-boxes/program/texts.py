"""texts.py: all Lean texts of one root of WDL1.R6P from its line in the table (records.line_in)."""
import boxes
import r6p_text as T


def certificate_boxes(r):
    """{leaf: (pc, h)}"""
    b = {k: boxes.certificate_box(*v) for k, v in boxes.spans(r).items()}
    for (m, ks), c in zip(r['chunks'], r['cert']):
        for j, v in (c or {}).get('boxes', {}).items():
            b[ks[j]] = v[:3], v[3:]
    return b


def texts(r, certs=None, want=None):
    """yields (module, text); certs: function (entry of the file, tag, boxes) -> [(W, P)], None leaves the files of certificates out; want: only these modules"""
    ok = (lambda m: True) if want is None else (lambda m: m in want)
    rs, rg = T.names(r)
    if ok(rs):
        yield rs, T.text_RS(r)
    if ok(rg):
        yield rg, T.text_RG(r)
    b = None
    for m, ks in r['lchunks']:
        if ok(m):
            b = b or certificate_boxes(r)
            yield m, T.text_L(r, m, ks, {k: [x - y for x, y in zip(*b[k])] + [x + y for x, y in zip(*b[k])] for k in ks})
    for (m, ks), c in zip(r['chunks'], r['cert']):
        if certs and ok(m) and c and c['kernel'] in 'HS':            # the others are not in this table
            b = b or certificate_boxes(r)
            cs = certs(m, c, r['tag'], [b[k] for k in ks])
            fast = c['check'] == 'q' or r['form'].endswith('q') and c['check'] != 'p'
            old = [j for j, k in enumerate(ks) if k in r['old']]
            yield m, T.text_LF(m, r['tag'], r['n'], cs) if r['form'] == 'v3f' else T.text_LQ(m, r['tag'], r['n'], cs, old) if fast else T.text_LK(m, r['tag'], r['n'], cs)
