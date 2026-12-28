import sys
import itertools
import numpy as np

W3 = np.exp(2j * np.pi / 3)
PAIRS = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]


def positions(u):
    R01, R02, R03, R12, R13, R23 = u[4:10]
    out = []
    for z2 in np.roots([R01, -(R02 + R01 - R12), R02]):
        for z3 in np.roots([R01, -(R03 + R01 - R13), R03]):
            v = (z2 - z3) * ((R02 + R01 - R12 - R01 * z2) - (R03 + R01 - R13 - R01 * z3))
            out.append((abs(v - R23) / max(abs(R23), 1e-300), np.array([0, 1, z2, z3], complex)))
    out.sort(key=lambda q: q[0])
    return out[:2]


def esc_body(u):
    d = u[:4]
    for sg in (1, -1):
        near = [abs(d[k] - sg * 1j) < 0.35 for k in range(4)]
        if sum(near) == 3:
            return near.index(False)
        if sum(near) == 4:
            return 4
    return -1


def t1x(m, X):
    y = m * X ** -0.5
    best = 9.0
    for tau in itertools.product((0, 1), repeat=3):
        tau = (0,) + tau
        for sg in itertools.product((1, -1), repeat=3):
            sg = (1,) + sg
            A = sum(sg[k] * y[k] for k in range(4) if tau[k] == 0)
            B = sum(sg[k] * y[k] for k in range(4) if tau[k] == 1)
            if A == 0 and B == 0:
                return 0.0
            best = min(best, abs(abs(A) - abs(B)) / (abs(A) + abs(B)))
    return best


def analyse(rho, u):
    m = np.array([1.0, rho[0], rho[1], rho[2]])
    M = m.sum()
    qs, js, ax, xs = [], [], [], []
    for err, z in positions(u):
        X = z - (m * z).sum() / M
        a = m * np.abs(X) ** -0.5
        Q = a / (a.sum() - a)
        qs.append(Q.max()); js.append(int(Q.argmax()))
        xs.append(X)
        ax.append(t1x(m, X) if Q.max() <= 1 else 9.0)
    p3 = np.array([1 + u[a] * u[b] for a, b in PAIRS])
    p = p3 * u[4:10]
    E = sum(m[a] * m[b] * p[k] for k, (a, b) in enumerate(PAIRS))
    Smm = sum(m[a] * m[b] for a, b in PAIRS)
    h = min([abs((E * W3 ** k).imag) / abs(E) for k in range(3) if (E * W3 ** k).real >= Smm * (1 - 1e-9)] or [9.0])
    e = esc_body(u)
    xe = min(abs(X[e] / X[3]) for X in xs) if e in (0, 1, 2) else np.nan
    return qs, js, ax, h, e, xe


def main():
    aud = '--aud' in sys.argv
    n = kd = 0
    byE, opn = {}, []
    hdr = None
    with open(sys.argv[2], 'w') as fo:
        fo.write('id\ts\tmb\tt\tw\te\tQ1\tj1\tQ2\tj2\tT1DOM\tT1X\tHOLDdef\txe\n')
        for line in open(sys.argv[1]):
            if line.startswith('#') or not line.strip():
                if aud and hdr is None and line.startswith('#') and 'rho1' in line:
                    hdr = line.lstrip('#').rstrip('\n').split('\t')
                continue
            f = line.rstrip('\n').split('\t')
            if aud:
                if hdr is None:
                    hdr = f
                    continue
                r = dict(zip([h.strip() for h in hdr], f))
                rho = [float(r['rho1']), float(r['rho2']), float(r['rho3'])]
                v = [float(x) for x in r['u_re_im_20'].split(',')]
                pid = '%s|%s|%s|%s' % (r.get('point', ''), r.get('orbit', r.get('face_or_locus', '')), r.get('class', r.get('family_expvec_or_group', '')), r.get('expvec', ''))
            else:
                rho = [float(f[2]), float(f[3]), float(f[4])]
                v = [float(x) for x in f[12:32]]
                pid = f[5]
            u = np.array([complex(v[2 * k], v[2 * k + 1]) for k in range(10)])
            qs, js, ax, h, e, xe = analyse(rho, u)
            s, mb, t = rho[0] ** -0.5, rho[1] / rho[0], rho[0] / rho[2]
            dom = min(qs) > 1
            n += 1
            kd += dom
            c = byE.setdefault(e, [0, 0]); c[0] += 1; c[1] += dom
            if not dom:
                opn.append((min(ax), h, e, s, mb, t, xe, pid))
            fo.write('%s\t%.6g\t%.6g\t%.6g\t%.4g\t%d\t%.4g\t%d\t%.4g\t%d\t%d\t%.3g\t%.3g\t%.3g\n' %
                     (pid, s, mb, t, mb * t, e, qs[0], js[0], qs[1], js[1], dom, min(ax), h, xe))
    print('rows %d: T1DOM kills %d, T1-open %d; by escape body e (4 all, -1 none): %s' %
          (n, kd, n - kd, ' '.join('e%d %d/%d' % (k, v[1], v[0]) for k, v in sorted(byE.items()))))
    opn.sort(key=lambda q: max(q[0], q[1]))
    for q in opn[:12]:
        print('  open: T1X %.3g HOLDdef %.3g e %d s %.4g mb %.4g t %.4g |x_e| %.3g %s' % q)


main()
