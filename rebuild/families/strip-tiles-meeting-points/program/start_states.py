import os, sys, tempfile, numpy as np

def states(i, j, re_, im_):
    d = tempfile.mkdtemp(prefix='states_', dir=os.environ.get('WORK', None)); f = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'classes_at_a_point.py'); old, so = sys.argv, sys.stdout
    sys.argv = [f, str(i), str(j), repr(re_), repr(im_), '0.03', d + '/s']; sys.stdout = open(os.devnull, 'w')
    try: exec(compile(open(f).read(), f, 'exec'), {'__name__': '__main__', '__file__': f})
    finally: sys.argv = old; sys.stdout.close(); sys.stdout = so
    return dict(np.load(d + '/s_states.npz'))
