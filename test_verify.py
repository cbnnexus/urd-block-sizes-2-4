"""Adversarial checks using only the local certificate and lists."""
import random
import unittest
from copy import deepcopy
from itertools import combinations

from verify import ORDERS, audit, certificate, check, cycle_lengths, read


class TestDesigns(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lists = read("rounds.json")
        cls.starters = read("starters.json")

    def test_all_orders(self):
        rng = random.Random(338)
        for v in ORDERS:
            with self.subTest(v=v):
                data = self.lists[str(v)]
                expected = check(v, data)
                relabel = list(range(v))
                rng.shuffle(relabel)
                renamed = {k: [[[relabel[x] for x in block] for block in row]
                               for row in rounds] for k, rounds in data.items()}
                self.assertEqual(check(v, renamed), expected)
                # A valid list with altered order still must fail the recipe comparison.
                shuffled = deepcopy(data)
                shuffled["pairs"].reverse()
                self.assertEqual(check(v, shuffled), expected)
                with self.assertRaisesRegex(ValueError, "differ from recipe"):
                    audit(v, self.starters[str(v)], shuffled)
                for k in ("pairs", "fours"):
                    bad = deepcopy(data)
                    bad[k].pop()
                    self.assertRaises(ValueError, check, v, bad)
                    bad = deepcopy(data)
                    bad[k][0][0].pop()
                    self.assertRaises(ValueError, check, v, bad)
                    bad = deepcopy(data)
                    bad[k][1] = bad[k][0]
                    self.assertRaisesRegex(ValueError, "repeated pair", check, v, bad)
                    bad = deepcopy(data)
                    a, b = bad[k][0][:2]
                    a[0], b[0] = b[0], a[0]
                    self.assertRaises(ValueError, check, v, bad)
                    bad = deepcopy(data)
                    block = bad[k][0][0]
                    for label in (float(block[0]), False, -1, v, block[1]):
                        block[0] = label
                        self.assertRaises(ValueError, check, v, bad)
                broken = deepcopy(self.starters[str(v)])
                broken["matchings"][0] = broken["matchings"][1]
                self.assertRaises(ValueError, certificate, v, broken)

    def test_triangles(self):
        edges = {edge for t in range(0, 108, 3)
                 for edge in combinations(range(t, t+3), 2)}
        self.assertEqual(cycle_lengths(108, edges), [3]*36)


if __name__ == "__main__":
    unittest.main()

