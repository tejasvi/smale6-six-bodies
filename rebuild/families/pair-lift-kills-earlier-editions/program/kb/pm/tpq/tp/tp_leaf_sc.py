""
def leaf(q):
    assert PL.HL.PROG == 'dz_prog_sc_v1', PL.HL.PROG  # noqa: F821  (PL is set by the server)
    PL.HL.NEW = 0; k, t = PL.leafD(PL.kit(q['K5']), None, PL.models(q['e5']), q['lift'], 160, False)  # noqa: F821
    return dict(kind='tp', text=t) if k in ('dz', 'a') else dict(kind=None, why=str(t)[:60])
