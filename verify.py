#!/usr/bin/env python3
"""Exact finite certificates for Property B at uniformities five, six and seven."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations
from math import ceil, comb, factorial, gcd
from operator import itemgetter


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def choose(n, r):
    return comb(n, r) if 0 <= r <= n else 0


if hasattr(int, "bit_count"):
    bit_count = int.bit_count
else:

    def bit_count(x):
        return bin(x).count("1")


def ceildiv(a, b):
    return -(-a // b)


@lru_cache(None)
def sampling_bound(n, b, length, d, cap=1):
    """Concave upper bound for E[min(cap, #blocks in a random b-set)]."""
    if b < length or d == 0:
        return Fraction(0)
    if n == b:
        return Fraction(min(d, cap))
    q, r = divmod((n - length) * d, n)
    total = (n - r) * sampling_bound(n - 1, b, length, q, cap)
    if r:
        total += r * sampling_bound(n - 1, b, length, q + 1, cap)
    return total / n


@lru_cache(None)
def states(r):
    return [(i, t - i) for t in range(r + 1) for i in range(t + 1)]


# Six integer scores per outcome (x, y), in the order of the manuscript table.
# Divide by SCORE_UNIT to obtain the deletion-averaging functions.
SCORE_UNIT = 1_000_000
# fmt: off
SCORE_ROWS = (
    (       0,        0,        0,        0,        0,        0),  # 0, 0
    (       0,        0,  2520199,   352332,        0,  1787827),  # 0, 1
    ( 1200000,  1200000,  1200000,  1200000,  1200000,  1200000),  # 1, 0
    ( 3000000,        0,  3000000,  1500000,        0,  -893913),  # 0, 2
    ( -300000,  -300000,  -930049,  -388082,  -300000,  -746956),  # 1, 1
    (  900000,   900000,   900000,   900000,   900000,   900000),  # 2, 0
    ( 3000000,  3000000,  3000000, -1500000,  3000000,  3000000),  # 0, 3
    ( 3000000,  3000000,  3000000,  3000000,   200000,  3000000),  # 1, 2
    ( -100000,   107500,   320034,   -41278,  -100000,   197972),  # 2, 1
    ( 1100000,  1100000,  1100000,  1919490,  1100000,  1100000),  # 3, 0
    ( 3000000,  3000000,        0,  3000000,  3000000,  3000000),  # 0, 4
    ( 3000000,  3000000,  3000000,  3000000,  3000000,  3000000),  # 1, 3
    ( 3000000,  3000000,  3000000,  3000000,  3000000,  3000000),  # 2, 2
    ( -400000,  3000000, -1030049,  -897827,  3000000,  -846956),  # 3, 1
    ( 3000000,  2954386,  2686147,  2971845,  1000000,  2133334),  # 4, 0
    (       0,        0,        0,        0,        0,        0),  # 0, 5
    ( 3000000,  3000000,  3000000,  3000000,  3000000,  3000000),  # 1, 4
    ( 3000000,  3000000,  3000000,  3000000,  3000000,  3000000),  # 2, 3
    ( 3000000,  3000000,  3000000, -1500000,  3000000,  3000000),  # 3, 2
    ( 3000000,  3000000,  3000000,  3000000,  3000000,  3000000),  # 4, 1
    ( 1000000,  1000000,  2903918,  1000000,  1000000,  1000000),  # 5, 0
)
# fmt: on
DELETION_SCORES = tuple(zip(*SCORE_ROWS))


def check_deletion_scores():
    check(
        len(SCORE_ROWS) == len(states(5)) and all(len(row) == 6 for row in SCORE_ROWS),
        "Deletion scores must form a 21 by 6 table",
    )
    for weights in DELETION_SCORES:
        check(
            len(weights) == len(states(5)), "A deletion score has the wrong number of entries"
        )
        h = dict(zip(states(5), weights))
        for x, y in states(6):
            total = (
                x * h.get((x - 1, y), 0)
                + y * h.get((x, y - 1), 0)
                + (6 - x - y) * h.get((x, y), 0)
            )
            check(
                total >= 6 * SCORE_UNIT * int(x > 0 and y == 0),
                f"A deletion inequality fails at {x}, {y}",
            )


@lru_cache(None)
def mask_permutations(r):
    return [
        tuple(sum(1 << p[i] for i in range(r) if mask & (1 << i)) for mask in range(1 << r))
        for p in permutations(range(r))
    ]


def edges_of_profile(profile, r):
    rows = [mask for mask, count in enumerate(profile) for _ in range(count)]
    return tuple(
        sum(1 << v for v, mask in enumerate(rows) if mask & (1 << i)) for i in range(r)
    )


@lru_cache(None)
def petal_profiles(r):
    """Unlabeled r-petal families given by the multiplicities of membership masks."""
    if r == 0:
        return [bytes(1)]
    permutations_of_entries = [itemgetter(*perm) for perm in mask_permutations(r)]
    new = 1 << (r - 1)
    seen = set()
    representatives = []

    def extend(profile, occupied, first):
        key = bytes(profile)
        if key not in seen:
            seen.update(bytes(permute(key)) for permute in permutations_of_entries)
            if profile[new] or len(set(edges_of_profile(key, r))) == r:
                representatives.append(key)
        if not profile[new]:
            return
        for i in range(first, len(occupied)):
            mask = occupied[i]
            if profile[mask]:
                profile[mask] -= 1
                profile[mask | new] += 1
                profile[new] -= 1
                extend(profile, occupied, i)
                profile[new] += 1
                profile[mask | new] -= 1
                profile[mask] += 1

    for old in petal_profiles(r - 1):
        # Start with a disjoint new petal. Replace up to four private points
        # by old points, choosing their old membership masks in sorted order.
        profile = bytearray(old) + bytearray(new)
        profile[new] = 4
        occupied = [mask for mask, count in enumerate(old) if count]

        extend(profile, occupied, 0)
    return representatives


@lru_cache(None)
def petal_families(r):
    return [edges_of_profile(profile, r) for profile in petal_profiles(r)]


@lru_cache(None)
def union_histograms(r):
    keys = states(r)
    index = {t: i for i, t in enumerate(keys)}
    # The binomial moments only involve disjoint sets of labels. Compute
    # subset union sizes once per type, including on Python versions without popcount.
    disjoint_labels = [
        (i, j, index[bit_count(i), bit_count(j)])
        for i in range(1 << r)
        for j in range(1 << r)
        if not (i & j)
    ]
    rows = []
    for shape in petal_families(r):
        unions = [0]
        for edge in shape:
            unions += [a | edge for a in unions]
        sizes = [bit_count(u) for u in unions]
        hist = Counter(
            (state, sizes[i], sizes[j])
            for i, j, state in disjoint_labels
            if not (unions[i] & unions[j])
        )
        rows.append((sizes[-1], tuple((*key, count) for key, count in hist.items())))
    return rows


def newton_coefficients(values, r):
    # Newton coefficients in the binomial basis.
    h = dict(zip(states(r), values))
    return tuple(
        sum(
            (-1) ** (i + j - x - y) * choose(i, x) * choose(j, y) * h[x, y]
            for x in range(i + 1)
            for y in range(j + 1)
        )
        for i, j in states(r)
    )


@lru_cache(None)
def petal_bounds(n, b):
    """Bounds for counts d=0,...,6. Target is some opposite petal and no same-color petal."""
    den = choose(n, b)
    out = [Fraction(0)]
    for r in range(1, 6):
        keys = states(r)
        coeff = [newton_coefficients([int(x > 0 and y == 0) for x, y in keys], r)]
        if r == 5:
            coeff.extend(newton_coefficients(w, r) for w in DELETION_SCORES)
        maxima = [None] * len(coeff)
        ways = {
            (u, v): choose(n - u - v, b - u)
            for u in range(4 * r + 1)
            for v in range(4 * r + 1)
        }
        for size, geometry in union_histograms(r):
            if size > n:
                continue
            moments = [0] * len(keys)
            for j, u, v, count in geometry:
                moments[j] += count * ways[u, v]
            check(moments[0] == den, "The zeroth binomial moment must count all cuts")
            for i, coefficients in enumerate(coeff):
                value = sum(x * y for x, y in zip(coefficients, moments))
                if maxima[i] is None or value > maxima[i]:
                    maxima[i] = value
        out.append(Fraction(maxima[0], den))
        if r == 5:
            out.append(Fraction(min(maxima[1:]), SCORE_UNIT * den))
    return out


def link_capacity(n, k, d, t):
    """Upper bound on the number of incident edges at a degree-d vertex with >=t disjoint link neighbors."""
    if d <= t:
        return 0
    length = k - 1
    h = (n - 1) // length
    s = d - t
    upper = min(d, (h - 1) * d * s // t)
    if s == 1:
        # Good petals are disjoint from all other petals in the link.
        while upper and choose(n - 1 - upper * length, length) < d - upper:
            upper -= 1
    if s == 2:
        # Among good petals every component is a singleton or one intersecting pair.
        while upper and (upper // 2) * (length + 1) + (upper % 2) * length > n - 1:
            upper -= 1
    return upper


def integer_weights(values):
    common = 1
    for q in values:
        common = common // gcd(common, q.denominator) * q.denominator
    return common, [q.numerator * (common // q.denominator) for q in values]


def degree_envelope(degrees, values, count, total):
    """Floor of the upper concave hull at mean total/count, multiplied by count."""
    if count == 0:
        check(total == 0, "An empty degree class must have degree sum zero")
        return 0
    pts = []
    for d, y in zip(degrees, values):
        while len(pts) >= 2:
            a, A = pts[-2]
            b, B = pts[-1]
            if (B - A) * (d - b) > (y - B) * (b - a):
                break
            pts.pop()
        pts.append((d, y))
    for i, (x, X) in enumerate(pts):
        if x * count == total:
            return count * X
        if x * count > total:
            check(i > 0, "Degree mean below the envelope domain")
            a, A = pts[i - 1]
            return ((x * count - total) * A + (total - a * count) * X) // (x - a)
    raise ValueError("infeasible degree mean")


def envelope_nodes(first, last, top):
    """All relevant degree abscissae; every charge is affine beyond 2*top+2."""
    if first > last:
        return []
    end = min(last, max(first, 2 * top + 2))
    nodes = list(range(first, end + 1))
    if end < last:
        nodes.append(last)
    return nodes


def weighted_host_bound(n, k, m, weights, condition_degrees, turan=False, minimum=None):
    """Upper bound for sum w_t N_t in integer units."""
    total = k * m
    d0 = max(ceildiv(n - 1, k - 1), minimum or 0)
    extra = total - n * d0
    top = len(weights)
    last = min(m, d0 + extra)
    degrees = envelope_nodes(d0, last, top)
    capacities = {
        d: [link_capacity(n, k, d, t) for t in range(1, top + 1)] for d in range(d0, last + 1)
    }
    hard = []
    for i in range(top):
        t = i + 1
        hi = n if t < d0 else min(n, extra // (1 + t - d0))
        hard.append(
            min(
                m,
                choose(hi, k),
                (total - (n - hi) * d0) // k,
                degree_envelope(degrees, [capacities[d][i] for d in degrees], n, total) // k,
            )
        )
    separate_bound = sum(w * h for w, h in zip(weights, hard))

    @lru_cache(None)
    def turan_charge(d, i):
        # Disjointness graph of the d link petals has clique number <= pack.
        pack = (n - 1) // (k - 1)
        q, r = divmod(d, pack)
        directed = d * d - (pack - r) * q * q - r * (q + 1) ** 2
        max_degree = min(top, d - 1)
        bound = min(directed, d * max_degree)
        points = list(range(max_degree + 1))
        vals = [sum(weights[i:z]) for z in points]
        return degree_envelope(points, vals, d, bound)

    def suffix_bound(p, low, previous_max=-1):
        # low=0 denotes the unconditional degree range.
        hi = n - low
        left = total - low * p
        first = p + 1 if low else d0
        last = min(m, left - (hi - 1) * first) if hi else first - 1
        high_degrees = envelope_nodes(first, last, top)
        cap = list(hard)
        if low:
            for i in range(p - 1, top):
                cap[i] = min(cap[i], choose(hi, k), m - ceildiv(low * hi, (k * k) // 4))
        high_scores = [0] * len(high_degrees)
        low_score = 0
        mixed_at_vertex = ceildiv(low, k - 1)
        fixed = sum(w * h for w, h in zip(weights, cap))
        best = fixed
        for i in range(top - 1, -1, -1):
            # Further suffixes can only decrease this class bound. Once it lies
            # below the previous maximum, this class cannot increase it.
            if best <= previous_max:
                break
            fixed -= weights[i] * cap[i]
            if low:
                low_score += low * weights[i] * capacities[p][i]
            for idx, d in enumerate(high_degrees):
                z = capacities[d][i]
                if low and i + 1 >= p:
                    z = min(z, d - mixed_at_vertex)
                high_scores[idx] += weights[i] * z
            if turan:
                high = [min(y, turan_charge(d, i)) for d, y in zip(high_degrees, high_scores)]
                low_limit = min(low_score, low * turan_charge(p, i)) if low else 0
            else:
                high, low_limit = high_scores, low_score
            best = min(
                best, fixed + (low_limit + degree_envelope(high_degrees, high, hi, left)) // k
            )
        return best

    result = min(separate_bound, suffix_bound(0, 0))
    if condition_degrees:
        maximum = -1
        for p in range(d0, total // n + 1):
            for low in range(1, n + 1):
                hi = n - low
                left = total - low * p
                if hi * (p + 1) <= left <= hi * m:
                    maximum = max(maximum, suffix_bound(p, low, maximum))
        check(maximum >= 0, "No feasible minimum-degree multiplicity")
        result = min(result, maximum)
    return result


def balanced_bound(
    n, k, m, use_census=False, condition_degrees=False, turan=False, minimum=None
):
    a = n // 2
    b = n - a

    def monochromatic_probability(c):
        return Fraction(choose(c, k), choose(n, k))

    simple = sampling_bound(n, a, k, m) + sampling_bound(n, b, k, m)
    if simple < 1:
        return simple
    limit = (m - 1) // k
    prev = [Fraction(0), Fraction(0)]
    increments = []
    for t in range(1, limit + 1):
        cost = Fraction(0)
        for i, (own, opposite) in enumerate(((a, b), (b, a))):
            val = sampling_bound(n - k, opposite, k - 1, t)
            if use_census:
                check(
                    k == 5 and t <= 6,
                    "The petal census applies only to rank five and at most six petals",
                )
                val = min(val, petal_bounds(n - k, opposite)[t])
            val = max(prev[i], val)
            cost += monochromatic_probability(own) * (val - prev[i])
            prev[i] = val
        increments.append(cost)
    unit, weights = integer_weights(increments)
    unique = Fraction(
        weighted_host_bound(n, k, m, weights, condition_degrees, turan, minimum), unit
    )
    return min(
        simple, (sampling_bound(n, a, k, m, 2) + sampling_bound(n, b, k, m, 2) + unique) / 2
    )


@lru_cache(None)
def block_events(parts, pivot, length, side):
    """Balanced cuts of equal disjoint blocks, with the specified points fixed red."""
    cur = {(0, False, False, False, False): 1}
    for j, u in enumerate(parts):
        new = defaultdict(int)
        for (h, R, B, R2, B2), count in cur.items():
            for z in range(length - u + 1):
                red = u + z
                after = red - int(j == pivot)
                key = (
                    h + red,
                    R or red == length,
                    B or red == 0,
                    R2 or after == length,
                    B2 or after == 0,
                )
                new[key] += count * choose(length - u, z)
        cur = new

    def event(predicate):
        return Fraction(
            sum(
                c for (h, r, b, u, w), c in cur.items() if h == side and predicate(r, b, u, w)
            ),
            choose(2 * side, side),
        )

    return (
        event(lambda r, b, u, w: r and b),
        event(lambda r, b, u, w: not (r and b)),
        event(lambda r, b, u, w: not (r and b) and u and w),
    )


def partition_bound(k, n, m):
    # Conditional on a vertex whose degree is (n-1)/(k-1).
    length = k - 1
    d, remainder = divmod(n - 1, length)
    check(
        remainder == 0 and (n - 1) % 2 == 0,
        "Equal-sized blocks must partition an even number of points",
    )
    side = (n - 1) // 2
    outside = m - d
    A = block_events((0,) * d, None, length, side)[0]

    # Independent coefficient calculation for the initial extension conflict.
    def coefficient(allowed):
        poly = [1] + [0] * side
        for _ in range(d):
            poly = [
                sum(choose(length, j) * poly[i - j] for j in allowed if j <= i)
                for i in range(side + 1)
            ]
        return poly[side]

    check(
        A
        == 1
        + Fraction(
            coefficient(range(1, length)) - 2 * coefficient(range(length)),
            choose(2 * side, side),
        ),
        "The generating-function and block counts disagree",
    )
    if (k, n) == (5, 25):
        check(A == Fraction(83255, 676039), "Initial partition conflict differs at order 25")
    if (k, n) == (7, 67):
        check(
            A == Fraction(9667410266693168, 360971421700813287),
            "Initial partition conflict differs at order 67",
        )
    witness = (
        2
        * Fraction(choose(side, k), choose(n - 1, k))
        * sampling_bound(n - 1 - k, side, length, (outside - 1) // k)
    )
    worst = Fraction(0)
    for parts in combinations_with_replacement(range(length + 1), d):
        if sum(parts) != k:
            continue
        results = [
            block_events(parts, j, length, side)
            for j, num in enumerate(parts)
            if num and (not j or num != parts[j - 1])
        ]
        Q = results[0][1]
        check(
            all(r[1] == Q for r in results), "The pre-flip probability depends on the pivot"
        )
        worst = max(worst, 2 * Q + witness + 2 * max(r[2] for r in results))
    bound = A + outside * worst / 2
    targets = {
        (5, 25, 34): Fraction(91300, 96577),
        (7, 67, 139): Fraction(151859666389590606576, 152209616150509602685),
    }
    check(
        bound == targets[k, n, m], "Partition-extension bound disagrees with the manuscript"
    )
    return bound


# The rows of the finite calculation. Each order uses its stated sufficient test;
# the upper bound itself is computed from scratch, including all degree classes.
CONDITIONED = {6: {37, 39, 41, 43}, 7: {57, 59, 60, 61, 62, 63, 64, 66, 69, 70, 71, 73}}


def certificate(k, m):
    rows = []
    n = 2 * k - 1
    while n * ceildiv(n - 1, k - 1) <= k * m:
        if (k, n) == (5, 25):
            bound, method = partition_bound(k, n, m), "partition extension"
        elif (k, n) == (7, 67):
            min12 = balanced_bound(n, k, m, condition_degrees=True, turan=True, minimum=12)
            check(
                min12
                == Fraction(
                    34130492983526652278350141667010222293,
                    34247134040415272868962528622964800000,
                ),
                "Minimum-degree 12 bound disagrees at order 67",
            )
            bound = max(partition_bound(k, n, m), min12)
            method = "partition or minimum degree 12"
        else:
            census = k == 5 and 21 <= n <= 24
            turan = (k, n) == (7, 65)
            conditioned = n in CONDITIONED.get(k, ()) or census or turan
            bound = balanced_bound(
                n, k, m, use_census=census, condition_degrees=conditioned, turan=turan
            )
            method = "balanced cut"
            if census:
                method = "four-set census"
            elif turan:
                method = "Turan link"
            elif conditioned:
                method = "minimum degree"
        rows.append((n, bound, method))
        n += 1
    return rows


def check_small_examples():
    check_deletion_scores()
    for values in ((2, 7, 5, 8, 0), (0, 1, 4, 9, 16), (9, 6, 4, 1, 0)):
        for total in range(17):
            candidates = [
                sum(values[z] for z in seq)
                for seq in combinations_with_replacement(range(5), 4)
                if sum(seq) == total
            ]
            check(
                max(candidates) <= degree_envelope(range(5), values, 4, total),
                "Integer envelope below an enumerated degree sum",
            )
    # Enumerate every 2-uniform family on four vertices and every slice.
    edges = [(1 << i) | (1 << j) for i, j in combinations(range(4), 2)]
    for S in range(1 << len(edges)):
        E = [e for i, e in enumerate(edges) if S >> i & 1]
        for b in range(5):
            sizes = [sum(e & B == e for e in E) for B in range(16) if bit_count(B) == b]
            for cap in (1, 2):
                check(
                    Fraction(sum(min(cap, x) for x in sizes), len(sizes))
                    <= sampling_bound(4, b, 2, len(E), cap),
                    "Sampling recurrence below a direct capped expectation",
                )
    # Directly compute the two-color moment transform on a small non-disjoint example.
    family = (15, 113, 391)
    N = 9
    for b in (4, 5):
        distribution = Counter()
        for B in range(1 << N):
            if bit_count(B) == b:
                distribution[
                    sum(B & e == e for e in family), sum(B & e == 0 for e in family)
                ] += 1
        U = [0]
        for e in family:
            U += [x | e for x in U]
        moments = Counter()
        for i, X in enumerate(U):
            for j, Y in enumerate(U):
                if not (i & j or X & Y):
                    moments[bit_count(i), bit_count(j)] += choose(
                        N - bit_count(X | Y), b - bit_count(X)
                    )
        for i, j in states(3):
            check(
                moments[i, j]
                == sum(v * choose(x, i) * choose(y, j) for (x, y), v in distribution.items()),
                "Two-color binomial moment disagrees with direct counting",
            )


def check_labelled_mass():
    # Count the labelled families a second way, including vertex automorphisms.
    for r in range(1, 6):
        N = 4 * r
        maps = mask_permutations(r)
        total = 0
        for edges in petal_families(r):
            U = 0
            for e in edges:
                U |= e
            u = bit_count(U)
            rows = Counter(
                sum(1 << i for i, e in enumerate(edges) if e >> v & 1) for v in range(u)
            )
            sym = sum(
                all(rows.get(p[x], 0) == count for x, count in rows.items()) for p in maps
            )
            for count in rows.values():
                sym *= factorial(count)
            ways = factorial(N) // factorial(N - u)
            check(
                ways % sym == 0, "Automorphism order does not divide the number of injections"
            )
            total += ways // sym
        check(total == choose(choose(N, 4), r), f"Incorrect labelled mass at {r} petals")


def direct_slice_audit(b):
    # At the tight order 23, partition actual balanced subsets by the numbers
    # of opposite- and same-colored petals. This does not use binomial moments.
    N = 18
    number = choose(N, b)
    universe = (1 << number) - 1
    raw = [bytearray((number + 7) // 8) for _ in range(N)]
    for i, subset in enumerate(combinations(range(N), b)):
        for v in subset:
            raw[v][i // 8] |= 1 << (i % 8)
    columns = [int.from_bytes(x, "little") for x in raw]

    @lru_cache(None)
    def classify(e):
        other, same = universe, universe
        for i in range(N):
            if e >> i & 1:
                other &= columns[i]
                same &= universe ^ columns[i]
        return other, same, universe ^ (other | same)

    observed = [Fraction(0)]
    for r in range(1, 6):
        maximum = 0
        dual = [None] * len(DELETION_SCORES)
        for family in petal_families(r):
            if max(family).bit_length() > N:
                continue
            histogram = {(0, 0): universe}
            for e in family:
                other, same, mixed = classify(e)
                nxt = defaultdict(int)
                for (i, j), bits in histogram.items():
                    nxt[i + 1, j] |= bits & other
                    nxt[i, j + 1] |= bits & same
                    nxt[i, j] |= bits & mixed
                histogram = nxt
            counts = [bit_count(histogram[pos]) for pos in states(r)]
            check(
                sum(counts) == number,
                "Direct outcome histogram does not partition the slice",
            )
            maximum = max(
                maximum, sum(z for (x, y), z in zip(states(r), counts) if x and not y)
            )
            if r == 5:
                for h, weights in enumerate(DELETION_SCORES):
                    value = sum(z * w for z, w in zip(counts, weights))
                    dual[h] = value if dual[h] is None else max(dual[h], value)
        observed.append(Fraction(maximum, number))
        if r == 5:
            observed.append(Fraction(min(dual), SCORE_UNIT * number))
    check(observed == petal_bounds(N, b), "Direct and moment-based local bounds differ")
    print(f"Direct balanced-subset enumeration agrees at N=18, b={b}.")


def beta(a, b):
    return Fraction(factorial(a - 1) * factorial(b - 1), factorial(a + b - 1))


def integrate(xp, yp, L, U):
    """Integral of t^xp (1-t)^yp over [L,U] by the binomial theorem."""
    return sum(
        (-1) ** j * comb(yp, j) * (U ** (xp + j + 1) - L ** (xp + j + 1)) / (xp + j + 1)
        for j in range(yp + 1)
    )


def two_witness_integral(k, s, L, U):
    z = k - 1 - s
    return (
        integrate(z + k, k - 2, L, U)
        - L**k * integrate(z, k - 2, L, U)
        + (U**k - L**k) * integrate(z, k - 2, U, Fraction(1))
    ) / k


def two_witness_forward(k, s, L, U):
    z = k - 1 - s
    return sum(
        Fraction((-1) ** j * comb(k - 2, j), z + j + 1)
        * (
            (U**k - L**k) / k
            - (U ** (k + z + j + 1) - L ** (k + z + j + 1)) / (k + z + j + 1)
        )
        for j in range(k - 1)
    )


def extension_probability(k, s):
    # Vertices 0,1 are the named first and second vertices of the host.
    A = list(range(k, 2 * k - 1))
    B = A[:s] + list(range(2 * k - 1, 3 * k - 2 - s))
    N = 3 * k - 2 - s
    pred = [0] * N
    for v in A:
        pred[0] |= 1 << v
    pred[1] = 1 | sum(1 << v for v in B)
    for j in range(2, k):
        pred[j] = 2
    full = (1 << N) - 1

    @lru_cache(None)
    def ext(done):
        if done == full:
            return 1
        return sum(
            ext(done | 1 << i)
            for i, req in enumerate(pred)
            if not done >> i & 1 and (req & done) == req
        )

    return Fraction(ext(0), factorial(N))


def kernel(k, p):
    # Integral from 0 to p of (1-u^2)^(k-1).
    return sum(
        Fraction((-1) ** j * comb(k - 1, j), 2 * j + 1) * p ** (2 * j + 1) for j in range(k)
    )


def objective(k, m, p):
    q = Fraction(m, 2 ** (k - 1))
    a = Fraction(m * (m - 1), 4 ** (k - 1))
    return q * (1 - p) ** k + a * kernel(k, p)


def optimum_bracket(k, m):
    q = Fraction(m, 2 ** (k - 1))
    a = Fraction(m * (m - 1), 4 ** (k - 1))
    lo, hi = Fraction(0), Fraction(1)
    for _ in range(32):
        z = (lo + hi) / 2
        if a * (1 + z) ** (k - 1) < q * k:
            lo = z
        else:
            hi = z
    check(
        a * (1 + lo) ** (k - 1) <= q * k <= a * (1 + hi) ** (k - 1),
        "The derivative does not bracket the scalar minimizer",
    )
    # The tail term is decreasing and the central integral is increasing.
    lower = q * (1 - hi) ** k + a * kernel(k, lo)
    upper = min(objective(k, m, lo), objective(k, m, hi))
    return lo, hi, lower, upper


def shared_core_test(k):
    S = set(range(k - 1))
    e = set(range(k - 1, 2 * k - 1))
    H = [S | {v} for v in sorted(e)] + [e]
    fail = 0
    for order in permutations(range(2 * k - 1)):
        blue = set()
        for v in order:
            if not any(v in f and (f - {v}) <= blue for f in H):
                blue.add(v)
        criterion = set(order[: k - 1]) == S
        check(
            e.isdisjoint(blue) == criterion,
            "Greedy outcome differs from the shared-core criterion",
        )
        fail += criterion
    check(
        Fraction(fail, factorial(2 * k - 1)) == Fraction(1, comb(2 * k - 1, k)),
        "Shared-core probability disagrees with its binomial value",
    )


def forced_equal_test():
    k = 5
    e = set(range(k))
    core = set(range(k - 1))
    H = [set(z) for z in combinations(range(9), k) if set(z) != e]
    H += [core | {i} for i in (9, 10, 11)]
    valid = []
    for z in range(1 << 12):
        red = {v for v in range(12) if z >> v & 1}
        if all(f & red and f - red for f in H):
            valid.append(z)
            check(not (e & red and e - red), "A proper coloring split the forced-equal edge")
    check(len(valid) == 2, "Incorrect proper-coloring count for forced equality")


def check_first_moment(k):
    # Sampling edges with replacement is legitimate: duplicates may be discarded.
    n = max(2 * k - 1, k * k // 2)
    D = comb(n, k)
    counts = [comb(r, k) + comb(n - r, k) for r in range(n + 1)]
    blocked = min(counts)
    check(
        counts[n // 2] == blocked,
        "The monochromatic count is not minimized by a balanced cut",
    )

    def works(m):
        return (1 << n) * (D - blocked) ** m < D**m

    lo, hi = 0, 1
    while not works(hi):
        lo, hi = hi, 2 * hi
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if works(mid):
            hi = mid
        else:
            lo = mid
    m = hi
    check((1 << n) * (D - blocked) ** m < D**m, "Integer first-moment upper bound fails")
    check(
        (1 << n) * (D - blocked) ** (m - 1) >= D ** (m - 1),
        "First-moment threshold is not least",
    )


def check_sunflowers():
    for k in range(2, 8):
        for d in range(1, 9):
            t = Fraction(2, 5)
            a, b = t ** (k - 1), (1 - t) ** (k - 1)
            conditional = 1 - (1 - a) ** d - (1 - b) ** d + (1 - a - b) ** d
            multinomial = sum(
                comb(d, i) * comb(d - i, j) * a**i * b**j * (1 - a - b) ** (d - i - j)
                for i in range(1, d)
                for j in range(1, d - i + 1)
            )
            check(
                conditional == multinomial,
                "Sunflower inclusion-exclusion disagrees with the multinomial count",
            )


def check_witnesses():
    for k in range(2, 10):
        L, U = Fraction(2, 5), Fraction(3, 5)
        one = integrate(k - 1, k - 1, Fraction(0), Fraction(1))
        check(
            one == beta(k, k) == Fraction(1, (2 * k - 1) * comb(2 * k - 2, k - 1)),
            "Beta integral for one oriented pair differs",
        )
        check(
            integrate(k - 1, k - 1, L, U) * 4 ** (k - 1) == kernel(k, U - L),
            "Window integral and centered kernel differ",
        )
        for s in range(k):
            a = two_witness_integral(k, s, Fraction(0), Fraction(1))
            check(a == beta(2 * k - s, k - 1) / k, "Two-witness beta integral differs")
            check(
                two_witness_integral(k, s, L, U) == two_witness_forward(k, s, L, U),
                "Integrating the two-witness region in the opposite order differs",
            )
            if k <= 5:
                check(
                    extension_probability(k, s) == a,
                    "Linear-extension probability differs from the beta integral",
                )
        check(
            two_witness_integral(k, k - 1, L, U) == integrate(k - 1, k - 1, L, U) / (k - 1),
            "Maximal-overlap window probability differs",
        )
    for k in (2, 3, 4):
        shared_core_test(k)
    forced_equal_test()
    for k in (4, 5, 6, 7):
        check_first_moment(k)
    check_sunflowers()
    for k, q in [(16, 2), (32, 3), (64, 4), (128, 5)]:
        _, _, lower, upper = optimum_bracket(k, q * 2 ** (k - 1))
        check(
            0 < lower <= upper and upper - lower < Fraction(1, 1000000),
            "Minimum of the scalar bound lies outside its prescribed bracket",
        )
    print(
        "Arrival integrals, linear extensions, greedy orders and coloring witnesses verified."
    )


# For each rank the endpoint, the order with the weakest exclusion, and its value.
ENDPOINTS = (
    (5, 34, 25, 23, Fraction(2698431, 2704156)),
    (6, 68, 45, 41, Fraction(6451580395470783899, 6460247262227759000)),
    (
        7,
        139,
        74,
        68,
        Fraction(
            10593847912245959513962100071071750535397,
            10594731439114024831712102257609971600000,
        ),
    ),
)


# Maximizing vertex order and upward rounding in millionths for each printed row.
ORDER_TABLE = {
    5: {
        "balanced cut": (20, 988803),
        "four-set census": (23, 997883),
        "partition extension": (25, 945360),
    },
    6: {"balanced cut": (40, 998315), "minimum degree": (41, 998659)},
    7: {
        "balanced cut": (68, 999917),
        "minimum degree": (61, 999163),
        "Turan link": (65, 999812),
        "partition or minimum degree 12": (67, 997701),
    },
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--rows", action="store_true", help="print the certificate for every vertex order"
    )
    parser.add_argument(
        "--direct", action="store_true", help="also count the two tight petal slices directly"
    )
    args = parser.parse_args()
    check_small_examples()
    check_labelled_mass()
    counts = [len(petal_families(d)) for d in range(1, 6)]
    check(counts == [1, 4, 25, 278, 5532], "Unexpected number of unlabeled petal families")
    print(
        "Four-set types:",
        ", ".join(map(str, counts)),
        "(labelled masses verified).",
        flush=True,
    )
    for k, m, last, tight_order, expected in ENDPOINTS:
        rows = certificate(k, m)
        check(
            [n for n, _, _ in rows] == list(range(2 * k - 1, last + 1)),
            f"Incomplete order range for k={k}",
        )
        maxima = {}
        for n, bound, method in rows:
            if method not in maxima or bound > maxima[method][1]:
                maxima[method] = (n, bound)
            check(0 <= bound < 1, f"Failed exclusion at k={k}, M={m}, n={n}: {bound}")
            if args.rows:
                print(f"  n={n}: {bound} ({method})")
        table = {
            method: (n, ceil(1_000_000 * bound)) for method, (n, bound) in maxima.items()
        }
        check(table == ORDER_TABLE[k], f"Finite inequality table differs for k={k}")
        n, worst, _ = max(rows, key=lambda row: row[1])
        check((n, worst) == (tight_order, expected), f"Incorrect extremal row for k={k}")
        print(
            f"m({k}) >= {m + 1}: orders {2 * k - 1}..{last}, largest bound {worst} at n={n}.",
            flush=True,
        )
    tight_petals = {
        11: [(11, 102), (363, 1768), (519, 1768), (2971, 7956), (3547, 7956), (8141, 15912)],
        12: [(11, 68), (951, 3094), (1165, 2652), (866, 1547), (573, 884), (3422, 4641)],
    }
    for size, fractions in tight_petals.items():
        check(
            petal_bounds(18, size)[1:] == [Fraction(a, b) for a, b in fractions],
            f"Petal probability table differs at N=18, b={size}",
        )
    if args.direct:
        for size in (11, 12):
            direct_slice_audit(size)
    check_witnesses()


if __name__ == "__main__":
    main()
