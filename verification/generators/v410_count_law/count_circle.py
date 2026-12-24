"""Certificate on the unit circle for the count of unstable directions (half-plane conditions, runs of + of length at
most the given bound), in complex ball arithmetic. Usage: python count_circle.py 25. Needs count_witness.py beside it."""
import sys
if not __debug__:
    sys.exit("run without -O: the tests of this program are assert statements")
import argparse
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from runpy import run_path

from flint import acb, arb, ctx

base = run_path(str(Path(__file__).with_name("count_witness.py")))
g, y_ball = base["g"], base["y_ball"]
ctx.prec = 100
GRID = 1 << 64


def disk(box):
    center = acb(box.real.mid(), box.imag.mid())
    radius = abs(acb(box.real.rad(), box.imag.rad())).upper()
    return center, radius


def hull(previous, image, slack):
    c, r = image
    if previous is None:
        return c, (r + slack).upper()
    a, b = previous
    distance = abs(c - a).upper()
    if (distance + r).upper() <= b:
        return None
    if (distance + b).upper() <= r or distance.is_zero():
        return c, (max(b, r) + slack).upper()
    radius = (distance + b + r) / 2
    mid = a + ((radius - b) / distance) * (c - a)
    center, error = disk(mid)
    # Check containment against the actual rounded centre.
    radius = max((abs(center - a) + b).upper(), (abs(center - c) + r).upper())
    return center, (radius + error + slack).upper()


class Cover:
    def __init__(self, bound, subdivisions):
        self.bound = bound
        self.step = GRID // subdivisions
        self.lower = -3 * GRID
        self.geometry = {}

    def cells(self, box):
        low, high = box
        assert self.lower <= low <= high < 0
        return range((low - self.lower) // self.step, (high - self.lower) // self.step + 1)

    def transitions(self, index):
        if index in self.geometry:
            return self.geometry[index]
        if index == -1:
            box = (0, 0)
        else:
            lo = self.lower + self.step * index
            box = (lo, lo + self.step)
        data = []
        for run in range(self.bound + 1):
            minus_box = g(box, -1, GRID)
            data.append((y_ball(minus_box, GRID), self.cells(minus_box), False))
            if run < self.bound:
                box = g(box, 1, GRID)
                data.append((y_ball(box, GRID), None, run > 0))
        self.geometry[index] = data
        return data

    def arc(self, left, right, denominator):
        pi = arb.pi()
        theta = pi * (left + right) / (2 * denominator)
        delta = (pi * (right - left) / (2 * denominator)).upper()
        mu_center = acb(theta.cos(), theta.sin())
        mu = mu_center + acb(arb(0, delta), arb(0, delta))
        slack = arb(1) / (1 << 29)
        boxes = {-1: (acb(arb(1) / 2), arb(0))}
        pending = {-1}
        coefficients = {}

        for updates in range(100000):
            if not pending:
                return len(boxes), updates, None
            index = pending.pop()
            if index not in coefficients:
                data = []
                for y, targets, positive in self.transitions(index):
                    c = (1 - 2 * y) * (1 - y)
                    d = 2 * y * c
                    ell = 1 - 2 * y + y * mu
                    data.append((c, d, ell, y, targets, positive))
                coefficients[index] = data
            value = boxes[index]
            for prefix, (c, d, ell, y, targets, positive) in enumerate(coefficients[index]):
                center, radius = value
                h = ell - d * center
                error = (abs(d) * radius).upper()
                # For negative-type steps test Re(H conjugate(mu)) directly.
                if positive:
                    margin = h.real - error
                else:
                    # On the circle mu*conj(mu)=1. Use that identity to avoid wrapping.
                    margin = y + ((1 - 2 * y - d * center) * mu.conjugate()).real - error
                if not margin > 0:
                    return len(boxes), updates, (index, prefix, "half-plane", str(margin))
                minimum = abs(h).lower()
                if not minimum > error:
                    return len(boxes), updates, (index, prefix, "pole bound", str(minimum - error))
                center_image, uncertainty = disk(ell * (y + c * center) / h)
                if not center_image.is_finite():
                    return len(boxes), updates, (index, prefix, "division enclosure")
                slope = abs(ell * c * (ell + 2 * y * y)).upper()
                image = (center_image,
                         (uncertainty + slope * radius / (minimum * (minimum - error))).upper())
                if targets is None:
                    value = image
                else:
                    for target in targets:
                        enlarged = hull(boxes.get(target), image, slack)
                        if enlarged is not None:
                            boxes[target] = enlarged
                            pending.add(target)
        return len(boxes), updates, ("update limit",)


def section(task):
    bound, subdivisions, depth, part, parts = task
    covers = {subdivisions: Cover(bound, subdivisions)}
    denominator = 1 << depth
    accepted = updates = 0

    def visit(lo, hi):
        nonlocal accepted, updates
        resolutions = [subdivisions]
        if (hi - lo) * 512 <= denominator:
            resolutions.append(4 * subdivisions)
        if (hi - lo) * 4096 <= denominator:
            resolutions.append(16 * subdivisions)
        for resolution in resolutions:
            if resolution not in covers:
                covers[resolution] = Cover(bound, resolution)
            _, count, failure = covers[resolution].arc(lo, hi, denominator)
            if failure is None:
                accepted += 1
                updates += count
                return
        if hi - lo == 1:
            raise RuntimeError(f"unresolved arc [{lo},{hi}]*pi/{denominator}, cell/prefix {failure}")
        mid = (lo + hi) // 2
        visit(lo, mid)
        visit(mid, hi)

    visit(denominator * part // parts, denominator * (part + 1) // parts)
    return part, accepted, updates


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("bound", type=int)
    parser.add_argument("--cells", type=int, default=128)
    parser.add_argument("--point", type=int, choices=range(5))
    parser.add_argument("--depth", type=int, default=15)
    parser.add_argument("--parts", type=int, default=32)
    parser.add_argument("--workers", type=int, default=4)
    args = parser.parse_args()
    assert GRID % args.cells == 0
    assert 0 < args.parts <= 1 << args.depth
    if args.point is not None:
        cover = Cover(args.bound, args.cells)
        print(cover.arc(args.point, args.point, 4))
        return
    tasks = [(args.bound, args.cells, args.depth, part, args.parts)
             for part in range(args.parts)]
    accepted = updates = 0
    with ProcessPoolExecutor(max_workers=args.workers) as executor:
        for part, arcs, count in executor.map(section, tasks):
            accepted += arcs
            updates += count
            print(f"PASS sector {part + 1}/{args.parts}: arcs={arcs}, updates={count}", flush=True)
    print(f"PASS exact count: R={args.bound}, bins/unit={args.cells}, "
          f"arcs={accepted}, updates={updates}")


if __name__ == "__main__":
    main()
