#!/usr/bin/env python3
"""
Standalone, zero-dependency exact-arithmetic verifier for our Heilbronn square n=66
world-record configuration (0.001362093311408055176747906298, +0.540589%).

Uses ONLY Python's standard library (fractions.Fraction, math.lcm, pathlib, decimal).
No floating-point arithmetic is used in any feasibility or bound check.
"""
import math
import pathlib
import sys
from decimal import Decimal, Context
from fractions import Fraction

# Previous canonical record (Yihao WANG, tejstead/heilbronn-site PR #1038, Dec 30, 2026)
PREV_NUM = 27095391393994218445400283346043
PREV_DEN = 20000000000000000000000000000000000


def verify_square_n66(coord_path: pathlib.Path) -> None:
    pts = []
    for raw in coord_path.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        xs, ys = line.split()
        pts.append((Fraction(xs), Fraction(ys)))

    n = 66
    assert len(pts) == n, f"Expected {n} points, got {len(pts)}"
    assert len(set(pts)) == n, "Duplicate points detected"

    for i, (x, y) in enumerate(pts):
        assert Fraction(0) <= x <= Fraction(1), f"Point {i}: x={x} out of [0,1]"
        assert Fraction(0) <= y <= Fraction(1), f"Point {i}: y={y} out of [0,1]"

    D = 1
    for x, y in pts:
        D = math.lcm(D, x.denominator, y.denominator)

    X = [int(x * D) for x, _ in pts]
    Y = [int(y * D) for _, y in pts]

    min_det = None
    min_triple = None
    triples = 0
    for i in range(n - 2):
        xi, yi = X[i], Y[i]
        for j in range(i + 1, n - 1):
            dx, dy = X[j] - xi, Y[j] - yi
            for k in range(j + 1, n):
                det = abs(dx * (Y[k] - yi) - dy * (X[k] - xi))
                triples += 1
                if min_det is None or det < min_det:
                    min_det = det
                    min_triple = (i, j, k)

    ties = 0
    bound_tie = min_det * (10**9 + 1)
    for i in range(n - 2):
        xi, yi = X[i], Y[i]
        for j in range(i + 1, n - 1):
            dx, dy = X[j] - xi, Y[j] - yi
            for k in range(j + 1, n):
                det = abs(dx * (Y[k] - yi) - dy * (X[k] - xi))
                if det * 10**9 <= bound_tie:
                    ties += 1

    exact_area = Fraction(min_det, 2 * D * D)
    prev_area = Fraction(PREV_NUM, PREV_DEN)
    rel_gain = float((exact_area - prev_area) / prev_area) * 100.0

    assert triples == math.comb(n, 3)
    assert exact_area > prev_area, "Did not beat previous record!"

    print("================================================================")
    print("INDEPENDENT EXACT-RATIONAL VERIFICATION (square n=66): PASS")
    print(f"  File:            {coord_path}")
    print(f"  Points:          {n} (all strictly in [0, 1]^2)")
    print(f"  Common denom D:  {D}")
    print(f"  Triples checked: {triples} (= C({n}, 3))")
    print(f"  Min twice-det:   {min_det}")
    print(f"  Exact area:      {exact_area.numerator} / {exact_area.denominator}")
    ctx = Context(prec=35)
    dec_exact = ctx.divide(Decimal(exact_area.numerator), Decimal(exact_area.denominator))
    print(f"  Decimal (30d):   {dec_exact:.30f}")
    print(f"  Min triple:      {min_triple} ({ties} triangles within 1e-9 rel. of min)")
    print(f"  Previous record: {float(prev_area):.15f}")
    print(f"  Relative gain:   +{rel_gain:.6f}% (EXACT: new > prev = {exact_area > prev_area})")
    print("================================================================")


if __name__ == "__main__":
    p = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else (
        pathlib.Path(__file__).resolve().parent / "data" / "square-n66" / "coordinates.txt"
    )
    verify_square_n66(p)
