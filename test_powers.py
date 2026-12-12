"""Offline cross-checks for the three additional bases."""
import hashlib
import json
from math import isqrt
import unittest

from power_search import run, classify
from verification.check_powers import BOUND, ROOT, exact, independent


def scalar(b, n):
    if n <= b:
        return 0
    status = 2
    k = 1
    while b**k < n:
        d = n-b**k
        if d == 1:
            status = 1
        elif any(d % p == 0 for p in range(2, isqrt(d)+1)):
            return 0
        k += 1
    return status


class Powers(unittest.TestCase):
    def test_small_intervals(self):
        for b, e in [(3, 9), (4, 7), (5, 6)]:
            target = [(n,t) for n in range(b+1, b**e+1) if (t := scalar(b,n))]
            for width in (9, 4096):
                result = [pair for r in run(b,e,width) for pair in r["hits"]]
                self.assertEqual(result, target)
            self.assertEqual(sorted(independent(b,e)), target)

    def test_power_edges(self):
        for b in BOUND:
            for k in range(1,8):
                for offset in (-1,0,1,2,3,397,401,402,467,468):
                    n = b**k+offset
                    if n > b:
                        self.assertEqual(classify(b,n), scalar(b,n))
                        self.assertEqual(exact(b,n), scalar(b,n))

    def test_archived_lists(self):
        # Git LFS SHA-256 object IDs from oeis/oeisdata, files/Axxx/bxxxxxx.txt.
        # Preserve the original number of trailing line feeds for each table.
        tables = {
            (4,1): ("A067528", 7, "a5bd01479ba539c8b11a37a64a5769b48e8e8c03e520fbcb12ea7b73ff988b79"),
            (4,2): ("A100348", 1, "6b8639ac30f78a2701a8a8d3cd048c96ba5152e15c4cd2dd90b4a013139ac5fa"),
            (5,2): ("A067529", 1, "895574aec26367880aee50ef6c922332002f9b8cf734afe8a50dba85c7e35adc"),
        }
        for b, e in BOUND.items():
            records = [json.loads(s) for s in (ROOT / f"base{b}.jsonl").read_text().splitlines()]
            self.assertEqual(len(records), e)
            cursor = b+1
            for k, row in enumerate(records):
                self.assertEqual((row["base"], row["k"], row["lo"]), (b,k,cursor))
                self.assertEqual(row["hi"], min(b**e,b**(k+1)+467))
                self.assertTrue(all(cursor <= n <= row["hi"] and t in (1,2)
                                    for n,t in row["hits"]))
                cursor = row["hi"]+1
            self.assertEqual(cursor, b**e+1)
            hits = [pair for r in records for pair in r["hits"]]
            self.assertEqual([n for n,t in hits if t == 1], {3:[4,10],4:[5,17],5:[6]}[b])
            if b == 3:
                self.assertEqual([n for n,t in hits if t == 2],
                                 [5,6,8,14,16,20,22,26,32,40,46,50,56,70,110,140,260,470,1190,1330])
            for (base,minimum), (seq,lines,sha) in tables.items():
                if base == b:
                    terms = [n for n,t in hits if t >= minimum]
                    data = "\n".join(f"{i} {n}" for i,n in enumerate(terms,1)) + "\n"*lines
                    self.assertEqual(hashlib.sha256(data.encode()).hexdigest(), sha, seq)
