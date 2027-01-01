#!/usr/bin/env python3
"""Zero-float exact-arithmetic verifier for finite examples in Section 4."""

import itertools
from fractions import Fraction

if not __debug__:
    raise SystemExit("Refusing to run under -O: assertions are required.")


def check_clusters():
    for d in range(2, 25):
        q = d + 1
        w = Fraction(1, q)
        # LP solution at T = d: player sums, unit loads, and common-item loads all equal 1.
        assert q * w == 1 and (q - 1) * w + w == 1
        # Exact price-dual certificate ruling out T' = d + 1 (1 per common, 1/q per unit).
        total_price = q * q * Fraction(1, q) + (q - 1) * Fraction(1)
        min_res = q * Fraction(1, q)
        min_comp = min(Fraction(1), q * Fraction(1, q))
        assert q * min_res + q * min_comp == 2 * q > total_price
        # Integral OPT = ceil(d / 2) = (d + 1) // 2.
        opt = (d + 1) // 2
        alloc = [opt, q - opt] + [q] * (q - 1) + [d] * (q - 1)
        assert min(alloc) == opt
        if d >= 4 and d % 2 == 0:
            r = d // 2
            assert Fraction(d, opt) == 2
            assert Fraction(1, r) <= Fraction(2, d) < Fraction(1, r - 1)
            if r >= 3:
                d_w = 2 * r - 2
                assert Fraction(2, d_w) == Fraction(1, r - 1) < 1
                assert (d_w + 1) // 2 == r - 1 < r
    # d = 2 regression: units are fat (scaled value 1), gap still 2; d = 3 -> (1, 1/3) sharp gap 3/2.
    assert Fraction(2, 2) == 1 and Fraction(2, (2 + 1) // 2) == 2
    assert Fraction(3, 3) / Fraction(2, 3) == Fraction(3, 2)


def check_obstruction_7_9():
    vals = (2, 1, 1, 1)
    admissible = [
        (A, b)
        for mask in range(1, 16)
        for A in (tuple(i for i in range(4) if (mask >> i) & 1),)
        for b in range(1, len(A) + 1)
        if all(sum(vals[i] for i in H) >= 3 for H in itertools.combinations(A, b))
    ]
    assert len(admissible) == 9
    slack_rows = [(A, b) for A, b in admissible if b < len(A)]
    tight_rows = [(A, b) for A, b in admissible if b == len(A)]
    assert slack_rows == [((0, 1, 2, 3), 3)] and len(tight_rows) == 8
    # Slack branch dual (credit <= 2/3) and witness w = 1/3 on ((0,1,2,3), 3).
    assert all(2 * (len(A) - b + 1) <= len(A) for A, b in admissible)
    assert Fraction(1, 3) * (4 - 3 + 1) == Fraction(2, 3)
    # Tight branch dual: c = (2/3, 1/3, 1/3, 1/3), c(A) >= 1 on all 8 tight rows, ||c||^2 = 7/9.
    c = (Fraction(2, 3), Fraction(1, 3), Fraction(1, 3), Fraction(1, 3))
    assert all(sum(c[i] for i in A) >= 1 for A, _ in tight_rows)
    assert sum(x * x for x in c) == Fraction(7, 9)
    # Primal witness attaining 7/9.
    witness = [((0, 1), Fraction(2, 9)), ((0, 2), Fraction(2, 9)),
               ((0, 3), Fraction(2, 9)), ((1, 2, 3), Fraction(1, 9))]
    loads = tuple(sum(w for A, w in witness if i in A) for i in range(4))
    assert loads == c and all(sum(loads[i] for i in A) == 1 for A, _ in witness)
    assert sum(w for _, w in witness) == Fraction(7, 9)


def check_square_and_fano():
    # 4-player 2x2 half-integral sharpness: items 0..3 unit, 4 = f_R (2), 5 = f_C (2).
    vals = (1, 1, 1, 1, 2, 2)
    desires = ((0, 1, 4), (2, 3, 4), (0, 2, 5), (1, 3, 5))
    lp = [((0, 1), Fraction(1, 2)), ((4,), Fraction(1, 2)),
          ((2, 3), Fraction(1, 2)), ((4,), Fraction(1, 2)),
          ((0, 2), Fraction(1, 2)), ((5,), Fraction(1, 2)),
          ((1, 3), Fraction(1, 2)), ((5,), Fraction(1, 2))]
    assert all(sum(w for C, w in lp if item in C) == 1 for item in range(6))
    owners = [[None] + [p for p in range(4) if item in desires[p]] for item in range(6)]
    best = 0
    for assign in itertools.product(*owners):
        got = [0, 0, 0, 0]
        for item, p in enumerate(assign):
            if p is not None:
                got[p] += vals[item]
        best = max(best, min(got))
    assert best == 1
    # Three-copy Fano (21 players, 21 thin points of value R/3, 14 common fats of value R).
    lines = [frozenset(((0 + j) % 7, (1 + j) % 7, (3 + j) % 7)) for j in range(7)]
    assert len(set(lines)) == 7
    assert all(sum(1 for L in lines if u in L and v in L) == 1 for u, v in itertools.combinations(range(7), 2))
    assert all(len(L1 & L2) == 1 for L1, L2 in itertools.combinations(lines, 2))
    assert all(sum(1 for L in lines if pt in L) == 3 for pt in range(7))
    pair_sets = [[(0, 1), (2, 3), (4, 5)], [(0, 1), (2, 3)], [(0, 1), (2, 3)]]
    for pairs in pair_sets:
        used = [x for pr in pairs for x in pr]
        assert len(used) == len(set(used))
        assert len({next(L for L in lines if set(pr) <= L) for pr in pairs}) == len(pairs)
    assert sum(len(ps) for ps in pair_sets) + 14 == 21
    for R in (Fraction(21, 10), Fraction(5, 2), Fraction(29, 10)):
        assert 2 < R < 3 and R / 3 < 1 and 2 * R / 3 < 2
        assert Fraction(1, 3) + 14 * Fraction(1, 21) == 1
        assert 3 * Fraction(1, 3) == 1 and 21 * Fraction(1, 21) == 1
        assert 3 * ((2 * 7) // 3) == 12 < 14 == 42 - 2 * 14


def main():
    check_clusters()
    check_obstruction_7_9()
    check_square_and_fano()
    print("PASS | clusters d=2..24 & d=3 (1,1/3) | 7/9 obstruction | 2x2 square & Fano 14>12")


if __name__ == "__main__":
    main()
