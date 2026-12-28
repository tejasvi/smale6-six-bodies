import pickle
import zlib

def zload(b):
    return pickle.loads(zlib.decompress(b))

class ZC:
    __slots__ = ('b',)

    def __init__(self, o):
        self.b = zlib.compress(pickle.dumps(o, protocol=5), 1)

    def __reduce__(self):
        return zload, (self.b,)

def _keep(b):
    z = ZC.__new__(ZC)
    z.b = b
    return z

class Keep(pickle.Unpickler):

    def find_class(self, m, n):
        return _keep if m == 'mmpack_v1' and n == 'zload' else super().find_class(m, n)
