#!/usr/bin/env python3
"""Checks the example blocks in examples.json directly from the definition. Python 3 only, no packages.

A block a x b x c is given as c layers. Bit b*x + y of a layer is the cell (x, y)."""
import json
from itertools import combinations, product
from pathlib import Path

for e in json.loads((Path(__file__).parent / "examples.json").read_text()):
    (a, b, c), layers = e["block"], e["layers"]
    assert len(layers) == c and all(0 <= m < 2 ** (a * b) for m in layers)
    cells = {(x, y, z) for x in range(a) for y in range(b) for z in range(c) if layers[z] >> (b * x + y) & 1}
    pairs = [list(combinations(range(n), 2)) for n in (a, b, c)]
    boxes = sum(all(p in cells for p in product(*box)) for box in product(*pairs))
    assert boxes == 0 and len(cells) == e["cells"], e
    print(f"{a} x {b} x {c}: {len(cells)} cells, no box with all 8 corners filled")
print("All examples are correct.")
