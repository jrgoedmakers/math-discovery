import json
import unittest
from itertools import product
from cycles import ROOT, advance, evolve


class Audit(unittest.TestCase):
    def test_records(self):
        def read(name):
            return json.loads((ROOT/"runs"/name/"search.json").read_text())

        audit = read("audit")
        expected = {g for g in product(range(-4, 5), range(-4, 5), range(2, 13))
                    if g[0] != g[1]}
        self.assertEqual(expected, {tuple(r["gene"]) for r in audit})
        hits = set()
        for row in audit:
            g = tuple(row["gene"])
            if row["counterexample"] is None:
                hits.add(g)
            else:
                x, y, u, v = row["counterexample"]
                self.assertNotEqual((x, y), (u, v))
                self.assertEqual(advance(g, x, y), (u, v))
        self.assertEqual(len(hits), 12)
        sampled = evolve(42, 40)
        self.assertEqual(sampled, {tuple(r["gene"]): r["error"] for r in read("cycles_42_40")})
        self.assertEqual(hits - sampled.keys(), {(-3,-1,12), (-2,-1,8)})
        self.assertEqual(len({tuple(sorted(g[:2])) for g in hits}), 5)
