"""Imports and two namespaces of a text brought to the names of the final library (table names.tsv): run on every text after tile.py."""
import re
import sys

def table(f):
    return dict((l.split()[:2] for l in open(f) if l.strip() and (not l.startswith('#'))))

def convert(t, T):
    out = []
    for l in t.split('\n'):
        m = re.match('^(\\s*(?:public )?import )([\\w.]+)(.*)$', l)
        if m:
            l = m.group(1) + T.get(m.group(2), m.group(2)) + m.group(3)
        else:
            l = re.sub("(?<![\\w'.])PTM\\.Pilot\\.LC(?![\\w'])", 'PTM.PilotM.LC', l)
            if re.match('^\\s*open\\b', l) and 'PTM.PilotM' not in l:
                l = re.sub("(?<![\\w'.])PTM\\.Pilot(?![\\w'.])", 'PTM.Pilot PTM.PilotM', l)
        out.append(l)
    return '\n'.join(out)
if __name__ == '__main__':
    T = table(sys.argv[1])
    if sys.argv[2] == '--stdout':
        sys.stdout.write(convert(open(sys.argv[3]).read(), T))
        sys.exit(0)
    n = 0
    for f in sys.argv[2:]:
        a = open(f).read()
        b = convert(a, T)
        if a != b:
            open(f, 'w').write(b)
            n += 1
    print('TO_M files %d changed %d' % (len(sys.argv) - 2, n))
