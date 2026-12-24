"""Schur-Cohn certificates for the count of unstable directions: the word (+^26,-,+^26,-,+^26) and the words with
one or two runs of length at most 26. Requires python-flint. A failed or undecided test raises an exception, so the
exit code is nonzero; no test is an assert statement, so python -O changes nothing."""
from functools import lru_cache

from flint import arb, arb_poly, ctx


def require(ok, what):
    if not ok:
        raise ValueError(f"check failed: {what}")


BITS = 384
GRID = 1 << (BITS - 40)
ctx.prec = BITS


@lru_cache(maxsize=1048576)
def root_bracket(v, sign, grid):
    """Integer grid bracket for G_sign(v/grid), using exact polynomial signs."""
    def test(u):
        return 8 * (grid - 2 * v) * u * u * (grid - u) - (grid - 2 * u) * grid**3

    if sign == 1:
        lo, hi = 0, grid // 2
    else:
        lo, hi = -grid, 0
        while test(lo) < 0:
            lo *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if sign * test(mid) < 0:
            lo = mid
        else:
            hi = mid
    return lo, hi


def g(box, sign, grid=GRID):
    lo, hi = box if sign == 1 else box[::-1]
    return root_bracket(lo, sign, grid)[0], root_bracket(hi, sign, grid)[1]


def y_ball(box, grid=GRID):
    lo, hi = box
    left = arb(grid - 2 * hi) / (2 * (grid - hi))
    right = arb(grid - 2 * lo) / (2 * (grid - lo))
    return left.union(right)


def transfer(y, ell, s, x):
    c = (1 - 2 * y) * (1 - y)
    return ell * s - 2 * y * c * x, y * ell * s + c * ell * x


def word_from_runs(runs):
    # Runs are listed in transfer order, starting at the terminal end.
    result = []
    for length in runs:
        if result:
            result.append(-1)
        result.extend([1] * length)
    return result


def characteristic(word):
    box = (0, 0)
    s, x = arb_poly([1]), arb_poly([arb(1) / 2])
    for sign in word:
        box = g(box, sign)
        y = y_ball(box)
        s, x = transfer(y, arb_poly([1 - 2 * y, y]), s, x)
    return s



def schur_inside(coefficients):
    """Count strict inside roots; strict comparisons also certify no boundary root."""
    offsets = []
    while len(coefficients) > 1:
        degree = len(coefficients) - 1
        a, b = coefficients[0], coefficients[-1]
        if abs(a) < abs(b):
            ratio = a / b
            coefficients = [coefficients[i] - ratio * coefficients[degree - i]
                            for i in range(1, degree + 1)]
            offsets.append((1, 1))
        elif abs(a) > abs(b):
            ratio = b / a
            coefficients = [ratio * coefficients[i] - coefficients[degree - i]
                            for i in range(1, degree + 1)]
            offsets.append((degree - 1, -1))
        else:
            raise ValueError(f"unresolved Schur comparison at degree {degree}")
    require(not coefficients[0].contains(0), 'last Schur coefficient')
    count = 0
    for offset, sign in reversed(offsets):
        count = offset + sign * count
    return count


def counterexample():
    word = word_from_runs((26, 26, 26))
    pairs = sum(a == b == 1 for a, b in zip(word, word[1:]))
    poly = characteristic(word)
    require(poly.degree() == len(word) == 80, 'degree')
    inside = schur_inside(poly.coeffs())
    require(pairs == 75 and inside == 6, (pairs, inside))
    print(f"PASS counterexample: N=81, runs=(26,26,26), "
          f"pairs={pairs}, inside={inside + 1}, outside={80 - inside}, boundary=0")


def short_families():
    for a in range(1, 27):
        require(schur_inside(characteristic(word_from_runs((a,))).coeffs()) == 1, a)
        for b in range(1, 27):
            word = word_from_runs((a, b))
            require(schur_inside(characteristic(word).coeffs()) == 3, (a, b))
    print("PASS all 26 one-run and 676 two-run patterns, with a single "
          "separating minus in the two-run family")


if __name__ == "__main__":
    counterexample()
    short_families()
