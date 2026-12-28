"""digits_probe.py: prints "same" if hypot (and with it the absolute value of a complex number) is rounded on this system as in glibc 2.43, with which our files were made; else "other"."""
import hashlib, struct, numpy
a = [((37 * i) % 1009) / 7 for i in range(4000)]; b = [((53 * i) % 1013) / 9 for i in range(4000)]
v = [abs(complex(x, y)) for x, y in zip(a, b)] + [float(numpy.hypot(x, y)) for x, y in zip(a, b)] + [float(abs(numpy.complex128(complex(x, y)))) for x, y in zip(a, b)]
print('same' if hashlib.sha256(struct.pack('<%dd' % len(v), *v)).hexdigest()[:16] == 'cb79e5b71277cd33' else 'other')
