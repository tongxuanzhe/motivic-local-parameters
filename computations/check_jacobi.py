"""Independent small-case checks for the descent example. Python 3.10+, SymPy.

All arithmetic for the distinguished Jacobi eigenvalue is performed modulo
p^2, directly from its defining sum, without Gauss sums or a digit formula.
The outputs are tests, not a proof about all p,n or the geometric realizations.
"""
from __future__ import annotations

import argparse
from itertools import product
from math import gcd
from typing import NamedTuple

from sympy import Poly, Symbol, isprime

X = Symbol("X")
CASES = [(2, n) for n in range(2, 11)] + [
    (3, 2), (3, 3), (3, 4), (3, 5), (3, 6),
    (5, 2), (5, 3), (5, 4), (7, 2), (7, 3), (11, 2), (13, 2)
]


def require(condition, diagnostic):
    if not condition:
        raise ArithmeticError(diagnostic)


def modulus(p: int, n: int):
    """Find any monic polynomial irreducible mod p. Coefficients start at X^0."""
    for a in product(range(p), repeat=n-1):
        for b in range(1, p):
            poly = Poly.from_list([1, *a, b], gens=X, modulus=p)
            if poly.is_irreducible:
                return (b, *reversed(a))
    raise ArithmeticError("no irreducible polynomial found")


class Unramified:
    """(Z/p^2 Z)[X]/(f) for a monic f with irreducible reduction."""

    def __init__(self, p: int, n: int):
        self.p, self.n, self.q, self.mod = p, n, p**n, p*p
        self.f = modulus(p, n)
        self.one = (1,) + (0,) * (n-1)
        self.zero = (0,) * n
        self.reduction = [(i, a) for i, a in enumerate(self.f) if a]

    def mul(self, a, b):
        n = self.n
        c = [0]*(2*n-1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    c[i+j] += ai*bj
        for k in range(2*n-2, n-1, -1):
            for i, fi in self.reduction:
                c[k-n+i] -= c[k]*fi
        return tuple(ci % self.mod for ci in c[:n])

    def power(self, a, k):
        out = self.one
        while k:
            if k & 1:
                out = self.mul(out, a)
            k >>= 1
            if k:
                a = self.mul(a, a)
        return out

    def teich(self, a):
        # Taking the qth power once gives the Teichmuller lift mod p^2.
        x = self.power(a, self.q)
        require(tuple(u % self.p for u in x) == tuple(u % self.p for u in a),
                ("reduction", self.f, a, x))
        require(self.power(x, self.q) == x, ("Teichmuller", self.f, a, x))
        return x

    def eigenvalue(self, j):
        # -sum_y [y(y-1)]^j. j is a positive representative mod q-1.
        total = [0]*self.n
        for y in product(range(self.p), repeat=self.n):
            if y == self.zero or y == self.one:
                continue
            z = self.mul(y, (y[0]-1,) + y[1:])
            term = self.power(self.teich(z), j)
            for i, t in enumerate(term):
                total[i] -= t
        return tuple(x % self.mod for x in total)


def inertia_orbits(p, n):
    m = p**n-1
    unseen = {i for i in range(1, m) if 2*i % m}
    count = len(unseen)
    orbits = []
    while unseen:
        start = next(iter(unseen))
        i = start
        orbit = []
        while i in unseen:
            orbit.append(i)
            unseen.remove(i)
            i = p*i % m
        require(i == start and n % len(orbit) == 0, ("orbit", start, orbit))
        orbits.append(orbit)
    require(count == 2*((m-1)//2), ("rank", p, n))
    require(any((-o[0]) % m in o for o in orbits) == (n % 2 == 0),
            ("archimedean test", p, n))
    return orbits


def check_fibres(p, n, bound=97):
    # Odd residue characteristics away from p. Test for <=1 repeated root,
    # with multiplicity exactly two whenever it occurs. Use integer powers
    # modulo the residue characteristic even when the exponent is large.
    m = p**n-1
    nodes = []
    for ell in range(3, bound+1, 2):
        if ell == p or not isprime(ell):
            continue
        roots = []
        for x in range(ell):
            f = (4*pow(x, m, ell)+4*p*pow(x, m-1, ell)+p) % ell
            df = (4*m*pow(x, m-1, ell)+4*p*(m-1)*pow(x, m-2, ell)) % ell
            if f or df:
                continue
            ddf = 4*(m-1)*(m*pow(x, m-2, ell)+p*(m-2)*pow(x, m-3, ell))
            require(ddf % ell and x, ("triple root", ell, p, n))
            roots.append(x)
        require(len(roots) <= 1, ("two nodes", ell, p, n))
        if roots:
            nodes.append(ell)
    return nodes


class Result(NamedTuple):
    p: int
    n: int
    genus: int
    char_order: int
    orbit: int
    jacobi_mod_p2: int
    self_dual_orbit: bool
    nodes_up_to_97: list[int]


def check(p, n):
    if not isprime(p) or n < 2:
        raise ValueError("a prime p and n >= 2 are required")
    m, b = p**n-1, (p+1)//2
    j = (-b) % m
    orbits = inertia_orbits(p, n)
    o = next(o for o in orbits if j in o)
    require(len(o) == n, ("distinguished orbit", p, n, j, o))
    ring = Unramified(p, n)
    a = ring.eigenvalue(j)
    require(not any(a[1:]) and a[0] % p == 0 and a[0] != 0, ("v != 1", p, n, j, a))
    # Test the leading coefficient as well as the valuation.
    # For odd p, G(-b)^2/G(-2b) has first coefficient computed with
    # (zeta_p-1)^(p-1)/p = -1 mod (zeta_p-1).
    from math import factorial
    # y(y-1) differs from y(1-y) by -1. The character gives (-1)^b.
    leading = -((-1)**b)*pow(factorial(b)**2, -1, p) % p
    require(a[0] == p*leading, ("leading coefficient", p, n, j, a, leading))
    if m < 150:
        other = ring.eigenvalue(p*j % m)
        require(a == other, ("Frobenius orbit", p, n, j, a, other))
    return Result(p, n, (m-1)//2, m//gcd(m, b), len(o), a[0],
                  any((-v[0]) % m in v for v in orbits), check_fibres(p, n))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", nargs=2, type=int, metavar=("P", "N"), action="append")
    args = parser.parse_args()
    print(" ".join(Result._fields), flush=True)
    cases = args.case or CASES
    for p, n in cases:
        print(*check(p, n), flush=True)
    print(f"{len(cases)} checks passed")


if __name__ == "__main__":
    main()
