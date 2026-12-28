"""Parameter maps of a family of charts: spec(name of a chart) returns the map or None."""
import importlib.util
import os
import re
_m = importlib.util.spec_from_file_location('ol_seam', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ol_tube_map_seam_v1.py'))
_o = importlib.util.module_from_spec(_m)
_m.loader.exec_module(_o)

def spec(chart):
    m = re.search(r'C1PS([MA])(c9p|c10|c11)(mX|pY|mY)?(Mix1|Mix3)(TP|TM)', chart)
    return _o.chart_seam(m.group(1), m.group(2), m.group(4).lower(), m.group(5), m.group(3)) if m else None
