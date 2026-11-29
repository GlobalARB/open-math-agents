"""Exact finite certificates for permutation Penney races. Python 3, standard library."""

from fractions import Fraction
from itertools import permutations
from math import comb, factorial, prod


def standardize(values):
    ranks = {value: rank for rank, value in enumerate(sorted(values))}
    return tuple(ranks[value] for value in values)


def representatives(k):
    for pattern in permutations(range(k)):
        complement = tuple(k - 1 - value for value in pattern)
        if pattern < complement:
            yield pattern


def boundary_certificate(a):
    """Return the suffix length that certifies all future horizons for this pattern."""
    k = len(a)
    b = a[-1:] + a[:-1]
    previous = {}
    for number_of_draws in range(1, 9):
        alphabet_size = number_of_draws + k - 1
        table = {}
        for boundary in permutations(range(alphabet_size), k - 1):
            signed_count = 0
            for new in range(alphabet_size):
                if new in boundary:
                    continue
                window = standardize(boundary + (new,))
                if number_of_draws == 1:
                    signed_count += (window == b) - (window == a)
                elif window != a and window != b:
                    dropped = boundary[0]
                    new_boundary = tuple(
                        rank - (rank > dropped) for rank in boundary[1:] + (new,)
                    )
                    signed_count += previous[new_boundary]
            table[boundary] = signed_count
        if number_of_draws > 1:
            assert sum(table.values()) > 0, (a, number_of_draws)
        positive_orders = {
            standardize(boundary)
            for boundary, count in table.items()
            if count > 0
        }
        if min(table.values()) >= 0 and len(positive_orders) == factorial(k - 1):
            return number_of_draws
        previous = table
    raise AssertionError(f"No finite certificate for {a}")


def gap_vector(shared, exclusive):
    gaps = [0] * (len(shared) + 1)
    for value in exclusive:
        gap = sum(other < value for other in shared)
        gaps[gap] += 1
    return gaps


def overlap(first, last, shift):
    """Number of total orders having these two prescribed overlapping windows."""
    left_shared = first[shift:]
    right_shared = last[:-shift]
    if standardize(left_shared) != standardize(right_shared):
        return 0
    left = gap_vector(left_shared, first[:shift])
    right = gap_vector(right_shared, last[-shift:])
    return prod(comb(x + y, x) for x, y in zip(left, right))


def margin(a):
    k = len(a)
    b = a[-1:] + a[:-1]
    q = Fraction(4, factorial(k))
    assert q * (1 - q) ** (k - 1) >= Fraction(2, factorial(k))
    r = 1 / (1 - q)
    leading = (
        overlap(a, a, 1) + overlap(b, a, 1)
        - overlap(a, b, 1) - overlap(b, b, 1)
    )
    error = Fraction(2 * (k + 1), factorial(k)) * r ** (k - 1)
    for shift in range(2, k):
        count = overlap(a, b, shift) + overlap(b, b, shift)
        scale = Fraction(factorial(k + 1), factorial(k + shift))
        error += r ** (shift - 1) * count * scale
    return leading - error


if __name__ == "__main__":
    for k in (3, 4):
        bounds = [boundary_certificate(a) for a in representatives(k)]
        print(f"k={k}, boundary lengths {bounds}")
    expected = {
        5: Fraction(2176777, 4950967),
        6: Fraction(296299476853, 367531993798),
        7: Fraction(38437119929722173533, 51772332649350123733),
    }
    for k, bound in expected.items():
        least_margin = min(margin(a) for a in representatives(k))
        assert least_margin == bound > 0
        print(f"k={k}, minimum normalized margin {bound}")
