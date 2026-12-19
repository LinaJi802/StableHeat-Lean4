#!/usr/bin/env python3
"""Independent integer interval calculation for Table 1 and its Lean checkpoints.

Python 3.10+, standard library only. The inputs are read from the original
manuscript as plain text. This program is never run by Lean. The checkpoint
files are read only after each complete 500-step computation.
"""
from __future__ import annotations

import hashlib
import re
from fractions import Fraction
from pathlib import Path
from typing import NamedTuple

ROOT = Path(__file__).resolve().parents[1]
TEX = ROOT / "manuscript" / "m12.15_lean.tex"
TRACE = ROOT / "StableHeat" / "Cert" / "Trace"
S = 10**76                      # fixed-point scale
N = 50                          # steps per unit of x
ORDER = 34
SIZE = 20                       # steps per Lean checkpoint block


class I(NamedTuple):
    """Closed enclosure [l/S, r/S]."""

    l: int
    r: int

    def __add__(self, other: I) -> I:
        return I(self.l + other.l, self.r + other.r)

    def __neg__(self) -> I:
        return I(-self.r, -self.l)

    def __sub__(self, other: I) -> I:
        return self + (-other)

    def __mul__(self, other: I) -> I:
        return raw_mul(self, other).div(S)

    def times(self, k: int) -> I:
        assert k >= 0
        return I(k * self.l, k * self.r)

    def div(self, n: int) -> I:
        assert n > 0
        return I(self.l // n, -((-self.r) // n))

    def hull(self, other: I) -> I:
        return I(min(self.l, other.l), max(self.r, other.r))

    def expand(self) -> I:
        d = (self.r - self.l) // 8 + 10**40
        return I(self.l - d, self.r + d)

    def within(self, other: I) -> bool:
        return other.l < self.l <= self.r < other.r


def raw_mul(x, y):
    """Integer product, still scaled by S^2."""
    a, b = x
    c, d = y
    endpoints = a*c, a*d, b*c, b*d
    return I(min(endpoints), max(endpoints))


def enc(n):
    x = Fraction(n) * S
    return I(x.__floor__(), x.__ceil__())


def conv(x, y, i):
    """Accumulate raw integer products before a single outward division."""
    lo = hi = 0
    for j in range(i + 1):
        left, right = raw_mul(x[j], y[i-j])
        lo += left
        hi += right
    return I(lo, hi).div(S)


ZERO, ONE, H = enc(0), enc(1), enc(Fraction(1, N))


def taylor(x, initial, alpha, n, total):
    """Taylor coefficients in the rescaled step variable tau in [0,1]."""
    a = enc(alpha)
    b = a - ONE
    c = enc(1 - 2 / (Fraction(alpha) - 1))
    w, u, g, v = ([z] for z in initial)
    xs = [x, H] + [ZERO] * (n - 1)
    xu, aw = [], []
    for i in range(n):
        xu.append(xs[i] - u[i])
        aw.append(a * w[i] - (ONE if i == 0 else ZERO))
        den = N * (i + 1)
        w.append((-(b * conv(xu, w, i))).div(den))
        u.append(((c if i == 0 else ZERO) + w[i].times(2) + conv(xu, u, i)).div(den))
        g.append(v[i].div(den))
        v.append((conv(xs, v, i) + conv(aw, g, i).times(2)).div(den))
    return tuple(sum(z, ZERO) if total else z[-1] for z in (w, u, g, v))


def fmt(z):
    sign = "-" if z < 0 else ""
    p, q = divmod(abs(z), S)
    return f"{sign}{p}.{q:076d}"


def verify_trace(side, history):
    """Check every coordinate, including the duplicated ends of adjacent blocks."""
    names = {f"{side}{k}.lean" for k in range(0, N*10, SIZE)}
    assert {p.name for p in TRACE.glob(side + "*.lean")} == names
    used = set()
    for k in range(0, 10*N, SIZE):
        text = (TRACE / f"{side}{k}.lean").read_text(encoding="utf8")
        rows = re.findall(r"^def e(\d+) : Box := (.*)$", text, re.M)
        assert [int(i) for i, _ in rows] == list(range(k, k+SIZE+1))
        for idx, row in rows:
            i = int(idx)
            actual = tuple(map(int, re.findall(r"-?\d+", row)))
            expected = tuple(b for interval in history[i] for b in interval)
            assert len(expected) == 8 and actual == expected, (side, k, i, actual, expected)
            used.add(i)
    assert len(used) == 501
    print(f"  Matched {len(used)} distinct checkpoints and {8*len(used)} integer endpoints.")


def check(alpha, initial_w, targets, side):
    y = (enc(initial_w), ZERO, ONE, ZERO)
    history = [y]
    max_checks = 0
    min_g = S
    for k in range(10 * N):
        x = enc(Fraction(k, N))
        slab = x.hull(x + H)
        d = tuple(i.expand() for i in y)
        for j in range(1, 5):
            step = taylor(slab, d, alpha, 1, False)
            image = tuple(i + ZERO.hull(z) for i, z in zip(y, step))
            if all(z.within(box) for z, box in zip(image, d)):
                break
            d = tuple(b if z.within(b) else b.hull(z).expand() for z, b in zip(image, d))
        else:
            raise ArithmeticError((alpha, k, "box failure"))
        assert all(z.within(I(-(10**6)*S, (10**6)*S)) for z in d)
        max_checks = max(max_checks, j)
        min_g = min(min_g, d[2].l)
        parts = taylor(x, y, alpha, ORDER-1, True)
        remainder = taylor(slab, d, alpha, ORDER, False)
        y = tuple(a + b for a, b in zip(parts, remainder))
        assert all(z.l <= z.r for z in y)
        history.append(y)
    print(f"alpha = {alpha}, w(0) = {initial_w}")
    for name, z, (left, right) in zip("ugv", y[1:], targets):
        assert z.within(I(enc(left).l, enc(right).r)), (name, z, left, right)
        print(f"  {name}(10) in [{fmt(z.l)}, {fmt(z.r)}]")
    print(f"  Maximum box tests = {max_checks}. Minimum lower bound for g = {fmt(min_g)}.")
    _, u, g, v = y
    if side == "L":
        assert u.r < 0 and min_g > enc("0.99988").r and 99*v.l > 20*g.r
    else:
        assert u.l > 5*S and g.r < 0
    verify_trace(side, history)
    print("  PASS")


def main():
    if not __debug__:
        raise SystemExit("Run without -O or PYTHONOPTIMIZE")
    source = TEX.read_bytes()
    print(f"TeX SHA256 = {hashlib.sha256(source).hexdigest()}")
    table = source.decode("utf8").split(r"\label{tab:shots}", 1)[1].split(r"\end{table}", 1)[0]
    rows = [re.findall(r"-?\d+\.\d+", line) for line in table.splitlines() if "$[" in line]
    assert [len(row) for row in rows] == [4, 4, 4, 4]
    for k, side in enumerate(("L", "R")):
        alpha, initial_w, u0, u1 = rows[k]
        g0, g1, v0, v1 = rows[k+2]
        check(alpha, initial_w, [(u0, u1), (g0, g1), (v0, v1)], side)
    print("TABLE 1 AND ALL 1000 STEPS PASSED")


if __name__ == "__main__":
    main()

