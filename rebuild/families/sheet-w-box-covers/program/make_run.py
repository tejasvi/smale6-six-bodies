"""make_run.py MODULE OUT

Writes the Lean file MODULE (and every other file of the same run) into OUT.
A run is one box of the cover. The table data/runs.tsv holds one line for each run:
  name of the run, chart, kind of certificate, start box (eight integers, unit 2^-64), 1 if the files are numbered, edition, processor (see make.sh)
The box is halved until a certificate is found for every part; the tree is then cut into the largest subtrees with
at most 600 leaves (kind r13s: 120), and each of them becomes one file, numbered from the left.
"""
import os, sys, re
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "gen"))
import gen_sheetW_chart_v3 as g3
import gen_sheetW_chart_v4 as g4
import sheetW_btree_core_v1 as core
import sheetW_witness_v2 as wit
import sheetW_r13s_v0, sheetW_r13s_v1
import resume_chart_v1 as res

R13S = {"0": sheetW_r13s_v0, "1": sheetW_r13s_v1}
WEIGHT_B7 = (0.5, 2.0, 2.0, 2.0)
LINKS = {"0": (4, 5), "1": (6, 4, 5)}     # chart B4P1_OUT: the order in which three reasons are tried
EARLY = {"B4": (32, 2), "B7C": (32, 2), "B4P1_OUT": (64, 2)}      # chart -> (part of the first plane, depth in the second)
_call = core.call_oracle
SIDE = int(os.environ.get("ORACLE_PROCESSES", "1"))     # so many pieces of the check program side by side; the answers and their order do not change
core.call_oracle = lambda lines, max_workers=1: _call(lines, max_workers=SIDE)


def tree(chart, kind, box, version):
    if kind == "r13s":
        r = R13S[version]
        if chart == "B4": return r.run_b4_r13s_tile_bfs(box, max_depth=115)
        if chart == "B7C": return r.run_b7c_r13s_tile_bfs(box, max_depth=125)
        return r.run_b7bulk_r13s_tile_bfs(box, WEIGHT_B7, max_depth=105)
    if kind == "any": return res.run_b7c_any_tile_bfs(box)
    if chart == "B7BULK": return g4.run_b7bulk_tile_bfs(box, WEIGHT_B7, max_depth=105)
    if chart == "B4P1_OUT" and version != "2":           # 2: the first five runs, still with the general test of the end of this function
        g4.LINK_MODES = LINKS[version]
        return g4.run_b4p1_out_tile_bfs(box, max_depth=90)
    if chart == "B7C":
        return core.run_exact_btree_bfs("B7C", box, [0, 1, 2, 3], (1.0, 1.0, 1.0, 1.0), g4.fast_eval_B7C_v4, wit.build_wit_B7C_v2,
                                        "B7C_AUTO", max_depth=120, max_open=400000, verbose=False)
    axes, weights, fast, witness, tag, depth, _ = g3.CHART_CFG[chart]
    return core.run_exact_btree_bfs(chart, box, axes, weights, fast, witness, tag, max_depth=depth, max_open=400000, verbose=False)


def early(chart, out):
    """the parts of a chart that are decided while it is cut into start boxes: files <chart>_e0000, e0001, .."""
    axes, _, _, witness, tag, _, _ = g3.CHART_CFG[chart]
    root = core.ROOT_BOXES[chart]; part, depth = EARLY[chart]
    skeleton, _, tiles = g3.build_ucorner_2d_prefilter(chart, root, witness, tag, max_u_w=core.S64 // part, p_split_depth=depth)
    g3._stitch_and_emit_early(skeleton, root, chart, {t: core.BNode("leaf") for t, _ in tiles}, {t: [] for t, _ in tiles}, out, [0], [])


def write_run(row, place):
    """writes all files of one run; place(name) says where a file goes; the name comes back when it is written"""
    run, chart, kind, box, numbered, version = row[:6]
    box = tuple(int(x) for x in box.split(" "))
    result = tree(chart, kind, box, version)
    if result[1]: sys.exit("%s: %d parts stay open" % (run, result[1]))
    _, parts = core.split_tree_into_shards(result[0], box, max_leaves=120 if kind == "r13s" else 600)
    for i, (part, node) in enumerate(parts):
        name = "%s_%03d" % (run, i) if numbered == "1" else run
        if kind == "r13s": R13S[version].write_r13s_shard(place(name), name, chart, part, node, chunk_size=10)
        elif kind == "any": res.write_b7c_any_shard(place(name), name, part, node, chunk_size=10)
        else: core.write_shard_lean(place(name), name, chart, part, node, chunk_size=10)
        yield name


def main():
    module, out = sys.argv[1], sys.argv[2]
    os.makedirs(out, exist_ok=True)
    rows = {}
    for line in open(os.path.join(HERE, "..", "data", "runs.tsv")):
        if not line.startswith("#"): f = line.rstrip("\n").split("\t"); rows[f[0]] = f
    run = module if module in rows else re.sub(r"_\d{3}$", "", module)
    if run not in rows: sys.exit("no run for " + module)
    own = os.path.join(out, ".run%d" % os.getpid())     # everything is written there first and then renamed, so that nobody meets half a file
    os.makedirs(own, exist_ok=True)
    ready = lambda name: os.replace(os.path.join(own, name + ".lean"), os.path.join(out, name + ".lean"))
    if rows[run][2] == "early":
        early(rows[run][1], own)
        for f in sorted(os.listdir(own)): ready(f[:-5])
    else:
        for name in write_run(rows[run], lambda name: os.path.join(own, name + ".lean")): ready(name)
    os.rmdir(own)
    if not os.path.exists(os.path.join(out, module + ".lean")): sys.exit("the run wrote no file " + module)


if __name__ == "__main__": main()
