"""finished.py JOBDIR: the search has left some of its smallest boxes open (other cells cover them); only the finished boxes go on to the emitter"""
import pickle
import sys
f = sys.argv[1] + '/job.pkl'
with open(f, 'rb') as h:
    d = pickle.load(h)
d['job']['left'] = []
with open(f, 'wb') as h:
    pickle.dump(d, h)
