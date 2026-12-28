"""leaf.py: one leaf: its records with their groups and boxes, and the cells into which the boxes cut it"""
import importlib


class Leaf:
    """mod: name; kind: printer; src: name of the maker's list of records (it stands in the head of the data file); kc: number of the exclusion test of every
    record; recs: list of dicts: pc, h (centre and half-widths of the parameter box, units of 2^-80), text (the record as it is printed), _g (group), _ta, _tbi,
    _ma, _mbi (first and last break of its box in the two parameters), chart; gkeys: the groups, (family, pc, h); tbr, mbr: the breaks; U: the record of the disc
    for the first two unknowns"""

    def cells(self):
        """the cells of the common refinement; cells that lie in the same records make one piece"""
        order, name, cells = [], {}, {}
        for i in range(len(self.tbr) - 1):
            for j in range(len(self.mbr) - 1):
                key = tuple(n for n, r in enumerate(self.recs) if r['_ta'] <= i < r['_tbi'] and r['_ma'] <= j < r['_mbi'])
                if key not in name:
                    name[key] = 'T%dM%d' % (i, j)
                    order.append(key)
                    cells[key] = []
                cells[key].append([str(self.tbr[i]), str(self.tbr[i + 1]), str(self.mbr[j]), str(self.mbr[j + 1])])
        return order, name, cells

    def files(self):
        """name -> text, by the printer of this leaf; beats: the limit of steps in the head, deep: the last file has the option maxRecDepth, which the others lack"""
        F = importlib.import_module('printers.' + self.kind).files(self)
        if self.beats != 400000:
            F = {n: t.replace('set_option maxHeartbeats 400000\n', 'set_option maxHeartbeats %d\n' % self.beats, 1) for n, t in F.items()}
        if self.deep:
            n = self.mod + 'Leaf.lean'
            F[n] = F[n].replace('set_option maxHeartbeats 400000\n', 'set_option maxHeartbeats 400000\nset_option maxRecDepth 200000\n', 1)
        return F
