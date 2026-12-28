"""cells.py: the root box of a column out of its number.  A cell stands in one byte: two numbers from -8 to 7, each plus 8."""
W = 1 << 37
SQ = 0xfbfaf9f8f7f6f5f4edecebeae9e8e7e6e5e4e3e2dedddcdbdad9d8d7d6d5d4d3d2d1cecdcccbcac9c8c7c6c5c4c3c2c1bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a898887868584838281807f7e7d7c7b7a797877767574737271706f6e6d6c6b6a696867666564636261605f5e5d5c5b5a595857565554535251504f4e4d4c4b4a494847464544434241403e3d3c3b3a3938373635343332312e2d2c2b2a2928272625242322211d1c1b1a19181716151413120b0a090807060504
HX = {0: 0xfbfaf9f8edecebeae9e8dedddcdbdad9d8cecdcccbcac9c8bfbebdbcbbbab9b8afaeadacabaaa9a89f9e9d9c9b9a99988f8e8d8c8b8a89887f7e7d7c7b7a79786f6e6d6c6b6a69685f5e5d5c5b5a59584f4e4d4c4b4a49483e3d3c3b3a39382e2d2c2b2a29281d1c1b1a19180b0a0908,
      1: 0xf7f6f5f4e7e6e5e4e3e2d7d6d5d4d3d2d1c7c6c5c4c3c2c1b7b6b5b4b3b2b1b0a7a6a5a4a3a2a1a0979695949392919087868584838281807776757473727170676665646362616057565554535251504746454443424140373635343332312726252423222117161514131207060504}
def cell(p, i): c = p >> 8 * i & 255; return (c >> 4) - 8, (c & 15) - 8
def root(u, k, w, j):
    """box number j of the chart u and the band k; w = how many cells it has on the first axis"""
    m = 8 * 2 ** k + w * (j // 25088); r = j % 25088; a, b = cell(HX[u], r // 224); c, d = cell(SQ, r % 224); return tuple(x * W for x in (m, m + w, a, a + 1, b, b + 1, c, c + 1, d, d + 1))
