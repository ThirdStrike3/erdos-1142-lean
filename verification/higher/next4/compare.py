"""Compare both complete hit lists on the overlap and extension."""
import json
from pathlib import Path

root = Path(__file__).resolve().parent
old = json.loads((root.parent / "evidence.jsonl").read_text().splitlines()[0])
new = json.loads((root / "scan.json").read_text())
if (old["base"], old["hi"], new["base"], new["lo"], new["hi"]) != (
        4, 4**19, 4, 5, 4**22):
    raise ValueError("unexpected search bounds")
if old["hits"] != new["hits"] or len(new["hits"]) != 103:
    raise ValueError("changed hit list")
if [n for n, t in new["hits"] if t != 2] != [5, 17]:
    raise ValueError("unexpected relaxed-only terms")
lines = iter((root / "check.txt").read_text().splitlines())
for k in range(18, 22):
    hits = []
    for line in lines:
        if line.startswith("hit "):
            hits.append(int(line.split()[1]))
        else:
            break
    else:
        raise ValueError("missing band")
    lo, hi = 4**k + 1, 4**(k+1)
    a, b, label, count, kind, size = line.split()
    if (int(a), int(b), label, kind, int(size)) != (lo, hi, "tested", "hits", len(hits)):
        raise ValueError(line)
    if int(count) < 463 or sorted(hits) != [n for n, t in new["hits"] if lo <= n <= hi]:
        raise ValueError(k)
if list(lines):
    raise ValueError("extra data")
print("Through 4^22: 101 strict, 103 relaxed, no additions above 4^19.")
