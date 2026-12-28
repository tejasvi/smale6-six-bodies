"""names.py: prints the name of every module that make_text.py can write, read out of the tables."""
import os, table


def all_names():
    out = [x[:-5].replace('/', '.') for x in open(os.path.join(table.DATA, 'texts.list')).read().split()]
    for l in open(os.path.join(table.DATA, 'cells.tsv')):
        key = l.split('\t', 1)[0]
        cell = table.Cell(key, l.rstrip('\n').split('\t'))
        if cell.packs:
            out += ['RWKB4T.%s.K%d' % (key, j) for j, (a, b) in enumerate(cell.packs) if b > a]
        else:
            out += cell.modules()
        if cell.kit:
            out.append('RWKB4T.%s.W' % key)
    out += ['RWKB4T.' + l.split('\t', 1)[0] for l in open(os.path.join(table.DATA, 'rootfiles.tsv'))]
    return sorted(set(out))


if __name__ == '__main__':
    print('\n'.join(all_names()))
