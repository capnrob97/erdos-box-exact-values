#!/usr/bin/env python3
"""Reads the search logs in logs/ and checks that every first layer was finished. Python 3 only, no packages."""
import re
from pathlib import Path

LOGS = Path(__file__).parent / "logs"
bad = 0
for p in sorted(LOGS.glob("*.log")):
    t = p.read_text()
    who, block, n = re.fullmatch(r"(\w+?)_(\w+?)_(\d+)", p.stem).groups()
    ok = "# exit code 0" in t
    m = re.search(r"RESULT .*?: (\w+) \| done (\d+) timeouts (\d+) not started (\d+) of (\d+)", t)
    if m:                                       # claude/layer_search.c
        answer = "possible" if m[1] == "POSSIBLE" else "impossible"
        done, total = int(m[2]), int(m[5])
        if answer == "impossible":
            ok &= m[1] == "IMPOSSIBLE" and done == total and m[3] == m[4] == "0"
    else:                                       # one line for each first layer
        rows = [l.split() for l in t.splitlines() if l and l[0].isdigit()]
        numbers = sorted(int(r[0]) for r in rows)
        total = len(numbers)
        ok &= numbers == list(range(total)) and all(r[-1] in ("YES", "NO") for r in rows)
        c = re.search(r"# RESULT .* of (\d+) classes|classes chosen", t)
        s = re.search(r"sample: (\d+)/(\d+) classes chosen", t)
        if s: ok &= int(s[1]) == int(s[2]) == total
        elif c and c[1]: ok &= int(c[1]) == total
        else: ok &= total == 1147               # 5x6x6: the program was asked for all 1147 classes
        answer = "possible" if any(r[-1] == "YES" for r in rows) else "impossible"
    bad += not ok
    print(f"{block} with {n} cells: {answer:10}  ({who}, {total} first layers)  {'complete' if ok else 'PROBLEM'}")
print("All logs complete." if not bad else f"{bad} logs have a problem.")
raise SystemExit(bool(bad))
