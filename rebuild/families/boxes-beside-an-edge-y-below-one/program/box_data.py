# box_data.py FORM NAME K TAU H T HT : the Lean text of the data file of one box tau = TAU +- H, t = T +- HT, on the standard output
# The 120 solutions at the middle of the box come on the standard input, one a line: family, unknown z, values of its steps (rough decimal numbers; Newton's method makes them exact).
# A line with ! behind them: number of the solution, of the polynomial (0 = z, then the steps), power of tau - TAU, power of t - T, and two small whole numbers that are added to its
# coefficient in units of 2^-128: where the box is narrow the last digits of the highest coefficients are rounding errors, which depend on the way by which the solution was once found.
# Then for each solution: Newton's method at (K + 3)^2 points of the box with 60 decimal digits (mpmath), a fit of degree K, and the test that Lean makes, in the same whole numbers
# over 2^128.  No floating-point number of the processor is used.
import sys
import size
size.K = int(sys.argv[3])
import follow  # noqa: E402
import texts  # noqa: E402
CK = follow.CK; EK = CK.EK; mp = CK.mp

FIRST = {'e3d': '.e3d', 'holder': '.holder', 'imNz': '.imNz', 'reNeg': '.reNeg'}
SLACK = 1 << 40


def number(a):
    return "⟨%d,%d,%d,%d⟩" % tuple(a)


def model(f, extra=0):
    return "⟨[%s],[%s],%d⟩" % (",".join("[" + ",".join(number(a) for a in row) + "]" for row in f[0]), ",".join(number(a) for a in f[1]), f[2] + extra)


def numbers(l):
    return "[" + ",".join("%d" % int(x) for x in l) + "]"


def whole(n):
    return (max(n, 0), max(-n, 0))


def second(form, test):
    """what a test needs beside its name"""
    name, x = test
    if name == 'j5':
        rows = "[" + ",\n      ".join("[" + ",".join(model(y) for y in row) + "]" for row in x['Q']) + "]"
        starts = "[" + ",\n      ".join(model(y) for y in x['cand']) + "]"
        return "(%s ⟨%s, %s,\n      %s,\n      %s,\n      %s⟩)" % ('some' if form == 'X' else '.j5', numbers(x['ra']), numbers(x['cb']), rows, starts, model(x['cTau']))
    if form == 'X':
        return 'none'
    if name in ('imR', 'e3R', 'holR'):
        return "(.%s %s)" % (name, model(x))
    return '.real' if name == 'real' else '.k'


def main():
    form, name = sys.argv[1:3]
    box = sys.argv[3:]
    tau, h, t, ht = (mp.mpf(x) for x in box[1:])
    BT, why = CK.base_tk(tau, h, t, ht)
    if BT is None:
        sys.exit(why)
    b0, C, found, old = BT['b0'], BT['C'], [], form != 'S'
    radii = [EK.fx(mp.mpf(10) ** -e) for e in (12, 9, 7, 6, 5, 4, 3, 2)]
    lines = sys.stdin.read().split('\n')
    more = {}
    for l in lines:
        if l[:1] == '!':
            i, m, a, b, x, y = (int(v) for v in l[1:].split())
            more.setdefault((i, m), []).append((a, b, x, y))
    for l in lines:
        if not l or l[0] == '!':
            continue
        kind, *x = l.split()
        x = [mp.mpf(v) for v in x]
        x = [mp.mpc(x[i], x[i + 1]) for i in range(0, len(x), 2)]
        pr = CK.PROGS[kind]
        z, near = follow.newton(pr, b0, x[0], x[1:])[:2]
        zf, xf, rf = follow.track(pr, kind, tau, h, t, ht, z, near, CK.rot_refs(pr, b0, z, near) if old else None)
        real = not old and kind in ('N', 'F') and abs(mp.im(z)) < mp.mpf(10) ** -30 and all(follow.small_im(f) for f in [zf] + xf)
        if real:
            zf = follow.realify(zf); xf = [follow.realify(f) for f in xf]
        for m, f in enumerate([zf] + xf):
            for a, b, u, v in more.get((len(found), m), []):
                c = f[0][a + b][b]
                f[0][a + b][b] = whole(c[0] - c[1] + u) + whole(c[2] - c[3] + v)
        k, why = EK.krawczyk(pr, BT, zf, xf, radii) if old else follow.krawczyk(pr, BT, zf, xf)
        if k is None:
            sys.exit('solution %d: %s' % (len(found), why))
        env = EK.cert_steps(C, pr['rot'], k['envB'], rf) if old else k['envB']
        done = follow.old_tests(pr, BT, env) if old else follow.tests(pr, BT, env, real)
        if done is None:
            sys.exit('solution %d: no test' % len(found))
        fs, two = done
        found.append("noncomputable def c%03d : %s := ⟨⟨.%s, ⟨%s, %d, %s⟩,\n  %s,\n  %s,\n  %s, %s, %s, %s, %s⟩,\n  %s,\n  %s,\n  %s,\n  %s⟩" % (
            len(found), texts.CLASS[form], kind, model(zf), k['rad'], model(k['A']), "[" + ",\n    ".join(model(f) for f in xf) + "]", "[" + ",\n    ".join(model(f) for f in rf) + "]",
            numbers(fs[0]), numbers(fs[1]), numbers(fs[2]), FIRST.get(two[0][0], '.e3d'), FIRST.get(two[1][0], '.e3d'), second(form, two[0]), second(form, two[1]),
            model(EK.ev_tk(CK.ZS[kind].t, env, C), SLACK), "[" + ",\n    ".join(model(EK.ev_tk(e.t, env, C), SLACK) for e in pr['comps'].values()) + "]"))
    if len(found) != 120:
        sys.exit('%d solutions' % len(found))
    L = texts.data_opening(form, name, box) + [texts.box_line(form, number(EK.ptc(tau)), number(EK.ptc(t)), EK.fx(h), box), "",
                                               "noncomputable def bc : List TK := [\n" + ",\n".join("  " + model(c) for c in BT['cands']) + "]", ""]
    for c in found:
        L += [c, ""]
    L += ["noncomputable def cl%02d : List %s := [%s]" % (j, texts.CLASS[form], ", ".join("c%03d" % i for i in range(10 * j, 10 * j + 10))) for j in range(12)]
    L += ["", "noncomputable def classes : List %s := " % texts.CLASS[form] + " ++ ".join("cl%02d" % j for j in range(12)), "", "end %s" % texts.space(name)]
    sys.stdout.buffer.write(("\n".join(L) + "\n").encode("utf-8"))


if __name__ == "__main__":
    main()
