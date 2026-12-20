"""Compare two full searches and the archived overlap, failing on any mismatch."""
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from check_powers import independent


def replay(b, e):
    old = b**(e-1)
    cursor = b+1
    known = []
    for line in (HERE.parent / 'powers' / f'base{b}.jsonl').read_text().splitlines():
        row = json.loads(line)
        if row['base'] != b or row['lo'] != cursor or row['hi'] < cursor:
            raise ValueError(row)
        cursor = row['hi']+1
        known.extend(row['hits'])
    if cursor != old+1:
        raise ValueError(cursor)
    result = json.loads(subprocess.check_output([sys.argv[1], str(b)]))
    hits = sorted(map(list, independent(b, e)))
    if (result['base'], result['lo'], result['hi'], result['hits']) != (
            b, b+1, b**e, hits):
        raise ValueError(result)
    if [h for h in hits if h[0] <= old] != known:
        raise ValueError('archive mismatch')
    result.update(overlap_through=old, new_hits=[h for h in hits if h[0] > old],
                  relaxed=len(hits), strict=sum(t == 2 for _, t in hits))
    print(json.dumps(result), flush=True)


if __name__ == '__main__':
    replay(4, 19)
    replay(5, 21)
