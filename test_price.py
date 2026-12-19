"""与已证定理的边界、有理样本和显示精度交叉检查。"""
from fractions import Fraction as F
from pathlib import Path
import unittest

from price_bounds import CENTER, W5, bill, debt, number, query_height, show, single, threshold, w5_table


class Prices(unittest.TestCase):
    def test_original(self):
        s = F(1, 128)
        self.assertEqual(threshold(s), F(335724517, 268369908))
        self.assertEqual(query_height(s), F(1409335305, 67076099))
        early, late, (lo, hi) = bill(s, F(5, 8), F(21, 8))
        self.assertTrue(F("0.03690393") < lo < hi < F("0.07819271"))
        self.assertEqual(hi, F(2751161053211, 35184372088832))
        self.assertEqual(late[0], late[1])
        self.assertEqual(early, (late[0]-hi, late[0]-lo))

    def test_threshold(self):
        self.assertEqual(threshold(F(1, 16)), F(84709, 64500))
        self.assertEqual(number("2^-40"), W5)
        for s in (F(1, 16), F(1, 20), F(1, 128), W5, F(1, 2**100)):
            c = threshold(s)
            u, v = 1/(2+2*s*s), F(1, 4)-F(3, 2)*s*s
            self.assertEqual(v*(3*u*v+(1-u)*c), F(1, 4))
            self.assertTrue(16*s*s < c-CENTER < 17*s*s)
            self.assertEqual(bill(s, c, F(3))[2], (0, 0))
            self.assertEqual(bill(s, c+s*s, F(3))[2], (0, 0))
            self.assertEqual(bill(s, CENTER, CENTER)[2], (0, 0))
            self.assertEqual(bill(s, CENTER, c)[2], debt(s, CENTER))
            for k in (2, 100, 10**25):
                x = s*s/k
                self.assertTrue(0 < debt(s, c-x)[0] <= debt(s, c-x)[1] <= x*x/(s*s))
                lo, hi = bill(s, c-x, c-x/2)[2]
                self.assertTrue(0 < lo <= hi <= x*x/(2*s*s))

    def test_w5(self):
        self.assertEqual(threshold(W5), F(
            1826877046663628647754619339079369535490837446629,
            1461501637330902918203679997013004561139233718260))
        self.assertEqual([i for i in range(33) if debt(W5, F(i, 16))[0] > 0], list(range(21)))
        lo, hi = debt(W5, CENTER)
        self.assertTrue(F("3.2e-69") < lo < hi < F("1.034e-24"))
        for point in (lo, hi, threshold(W5)-CENTER):
            self.assertTrue(F(show(point)) <= point <= F(show(point, True)))
        table = w5_table()
        rows = [line for line in table.splitlines() if line.startswith("| ") and line[2].isdigit()]
        self.assertEqual(len(rows), 33)
        self.assertIn("| 20 | 5/4 | 严格正 | [3.24254800120E-69, 1.03397576570E-24] |", table)
        self.assertIn("| 21 | 21/16 | 已供给 | 0 |", table)
        w5_doc = Path(__file__).with_name("W5复算.md")
        if w5_doc.is_file():
            self.assertEqual(w5_doc.read_text(encoding="utf-8").strip(), table)

    def test_first_correction(self):
        for s in (F(1, 16), F(1, 128), W5):
            h = CENTER+16*s*s
            x = threshold(s)-h
            self.assertTrue(52*s**4 < x < 54*s**4)
            lo, hi = bill(s, h, F(2))[2]
            self.assertTrue(52**2*s**6/2**1373 < lo <= hi < 54**2*s**6)
            self.assertTrue(F(31, 64) <= single(s)[0] < single(s)[1] < F(1, 2))

    def test_scope(self):
        for s, h, b in ((0, 0, 1), (F(1, 15), 0, 1), (W5, -1, 1), (W5, 2, 1), (W5, 0, 4)):
            with self.assertRaises(ValueError):
                bill(s, h, b)


if __name__ == "__main__":
    unittest.main()
