"""values of a program on a tube"""
import exact_boxes as RB

DEP = 18
LIM = 1 << DEP

def tubeOutsT(ly, Pg, O, cenD, rad, ps, seedD):
    outs, g = RB.tubeOuts(ly, Pg, O, cenD, rad, ps, seedD)
    return outs, (len(Pg) < LIM and g)
