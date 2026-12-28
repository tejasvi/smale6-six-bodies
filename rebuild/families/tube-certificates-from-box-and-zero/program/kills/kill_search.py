import sys, os
import kill_search_first as V7
from kill_search_first import *
from kill_search_first import conj, csq, bodytxt, block

class Tube3(V7.__dict__['Tube3']):

    def __init__(s, c):
        super().__init__(c)
        s.zeroed = []
        for q in range(6):
            if s.dR[q] > V7.T80:
                s.ul[q] = 0
                s.D['rl'][q] = 0
                s.dR[q] = V7.T80
                s.zeroed.append(q)

def solve(c):
    old = V7.Tube3
    V7.Tube3 = Tube3
    try:
        return V7.solve(c)
    finally:
        V7.Tube3 = old
