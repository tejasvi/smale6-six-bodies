"""store.py: how the tables in data/ are read.

data/index.xz            one line a module: its name TAB its block
data/blocks/<block>.zip  head.json (what is in it) and its parts, each packed for itself with LZMA (.xz).

A block holds whole texts (way "text"), or frames with what the table keeps of their small boxes (way "box"), or frames with all
numbers of their fold boxes (way "fold"). A table of numbers is kept column by column; in a column stand the first bytes of all rows,
then the second ones and so on, and of these first all upper and then all lower halves. So such a part holds only the values 0 to 15."""
import json
import lzma
import os
import sys
import zipfile
from array import array

DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "data")
CODE = {"<f8": ("d", 8), "<u8": ("Q", 8), "<u4": ("I", 4), "<u2": ("H", 2), "|u1": ("B", 1)}


class Block:
    def __init__(self, name):
        self.zip = zipfile.ZipFile(os.path.join(DATA, "blocks", name + ".zip"))
        self.head = json.loads(self.zip.read("head.json"))

    def part(self, name):
        return lzma.decompress(self.zip.read(name + ".xz"))

    def columns(self, name):
        """the columns of a table, each an array of numbers"""
        (kind, n, k), b, at, out = self.head["parts"][name], self.part(name), 0, []
        code, size = CODE[kind]
        for _ in range(k):
            c = bytearray(n * size)
            for i in range(size):
                c[i::size] = (int.from_bytes(b[at:at + n], "little") << 4 | int.from_bytes(b[at + n:at + 2 * n], "little")).to_bytes(n, "little")
                at += 2 * n
            a = array(code, bytes(c))
            if sys.byteorder == "big":
                a.byteswap()
            out.append(a)
        return out

    def column(self, name):
        return self.columns(name)[0]

    def rows(self, name):
        return zip(*self.columns(name))

    def files(self):
        """names and texts (or frames) of the block"""
        t, out, at = self.part("text").decode(), [], 0
        for n in self.column("lengths"):
            out.append(t[at:at + n])
            at += n
        return self.part("names").decode().split("\n"), out
