pass
import os, sys
K = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'ptmkit')
sys.path[:0] = [K + '/ptm/ptmlib', K + '/ptm', K]
