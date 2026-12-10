#!/usr/bin/env python3
"""Verify the 50-edge cyclic exclusion at uniformity five, using Python 3.8+."""

from itertools import combinations
from math import comb
from random import Random

BUDGET = 50
PALETTE_SIZE = 192


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def mask(vertices):
    return sum(1 << v for v in vertices)


def full_orbits(n, short):
    """Visit one representative containing 0 per full orbit, then list all translates."""
    full_set = (1 << n) - 1
    seen_at_zero = {e for e in short if e & 1}
    for rest in combinations(range(1, n), 4):
        edge = 1 | mask(rest)
        if edge in seen_at_zero:
            continue
        orbit = [edge]
        shifted = ((edge << 1) & full_set) | (edge >> (n - 1))
        while shifted != edge:
            orbit.append(shifted)
            shifted = ((shifted << 1) & full_set) | (shifted >> (n - 1))
        check(len(orbit) == n, f"Unexpected stabilizer at n={n}, edge={edge}")
        seen_at_zero.update(e for e in orbit if e & 1)
        yield orbit
    check(len(seen_at_zero) == comb(n - 1, 4), f"Incomplete enumeration at n={n}")


def proper(red, orbit):
    return all((red & edge) not in (0, edge) for edge in orbit)


def verify_order(n):
    short = []
    if n % 5 == 0:
        short = [mask(range(i, n, n // 5)) for i in range(n // 5)]
    full_count, remainder = divmod(comb(n, 5) - len(short), n)
    check(remainder == 0, "The predicted number of full orbits is nonintegral")
    q = BUDGET // n
    fits = bool(short) and q * n + len(short) <= BUDGET
    maximal = [(q, fits)]
    if short and not fits:
        maximal.append((q - 1, True))
    expected = sum(comb(full_count, r) for r, _ in maximal)

    rng = Random(901 + n)
    cuts = [mask(rng.sample(range(n), n // 2)) for _ in range(PALETTE_SIZE)]
    short_cuts = [cut for cut in cuts if proper(cut, short)]
    orbits = full_orbits(n, short)
    if q == 1:
        # Test each orbit as it is generated and stop at its first explicit coloring.
        pool = short_cuts if fits else cuts
        visited = 0
        for orbit in orbits:
            check(
                any(proper(cut, orbit) for cut in pool),
                f"Missing coloring at n={n}, orbit={orbit[0]}",
            )
            visited += 1
        counted = visited
        if short and not fits:
            check(bool(short_cuts), f"Missing coloring for the short orbit at n={n}")
            counted += 1
    else:
        # Bit i is set exactly when the i-th balanced cut is proper on the orbit.
        cut_masks = [
            sum(1 << i for i, cut in enumerate(cuts) if proper(cut, orb)) for orb in orbits
        ]
        visited = len(cut_masks)
        short_mask = sum(1 << i for i, cut in enumerate(cuts) if proper(cut, short))
        counted = 0
        for r, take_short in maximal:
            base = short_mask if take_short else (1 << len(cuts)) - 1
            for chosen in combinations(cut_masks, r):
                common = base
                for supported in chosen:
                    common &= supported
                if common == 0:
                    raise RuntimeError(
                        f"Missing common coloring at n={n}, type={(r, take_short)}"
                    )
                counted += 1
    check(visited == full_count and counted == expected, f"Incorrect census at n={n}")
    if n == 25:
        check(counted == 2258875, "Incorrect family count at n=25")
    return counted


def main():
    for n in range(9, 13):
        one_edge = comb(n // 2, 5) + comb(n - n // 2, 5)
        check(BUDGET * one_edge < comb(n, 5), f"Balanced-cut bound fails for n={n}")
    total = 0
    for n in range(13, 51):
        count = verify_order(n)
        print(f"n={n}: {count:,} maximal families with a proper coloring.", flush=True)
        total += count
    check(total == 12460935, "Incorrect total across orders 13 through 50")
    print(f"Total: {total:,} maximal cyclic families. All have property B.")


if __name__ == "__main__":
    main()
