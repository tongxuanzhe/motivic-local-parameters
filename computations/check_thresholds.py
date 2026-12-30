"""Point-count and descent checks for rank 6 and rank 42. Python 3.10+.

For each field, choose a polynomial basis whose X generates the nonzero
elements. Verify this by its order, then enumerate the images of x -> x^m.
Count the fibres of y^2+y directly through the absolute trace. The program
does not use a Jacobi sum, a Gauss sum valuation, or a period table.
"""
from collections import Counter
from math import gcd


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def factors(a):
    j = 2
    while j*j <= a:
        if a % j == 0:
            yield j
            while a % j == 0:
                a //= j
        j += 1
    if a > 1:
        yield a


class Field:
    def __init__(self, degree):
        self.n = degree
        self.q = 1 << degree
        order = self.q - 1
        prime_factors = list(factors(order))
        for p in range(self.q+1, 2*self.q, 2):
            self.modulus = p
            # An element of order q-1 forces this q-element ring to be a field.
            if self.power(2, order) == 1 and all(
                    self.power(2, order//r) != 1 for r in prime_factors):
                break
        else:
            raise ArithmeticError("polynomial not found")
        self.mask = 0
        for i in range(self.n):
            v = 1 << i
            tr = 0
            for _ in range(self.n):
                tr ^= v
                v = self.mul(v, v)
            require(tr in (0, 1) and v == 1 << i, ("trace", i, tr))
            self.mask |= tr << i
        require(self.mask != 0, "trace must be onto")

    def mul(self, x, y):
        r = 0
        while y:
            if y & 1:
                r ^= x
            x <<= 1
            if x >= self.q:
                x ^= self.modulus
            y >>= 1
        return r

    def power(self, x, n):
        out = 1
        while n:
            if n & 1:
                out = self.mul(out, x)
            n >>= 1
            x = self.mul(x, x)
        return out

    def trace(self, x):
        return (x & self.mask).bit_count() % 2

    def count(self, m):
        # m odd. There is one point at infinity, and two above zero.
        e = gcd(m, self.q-1)
        size = (self.q-1)//e
        x = 1
        step = self.power(2, e)
        z = 0
        for i in range(size):
            z += 1 - self.trace(x)
            x = self.mul(step, x)
            require(x != 1 or i == size-1, ("premature cycle", i))
        require(x == 1, "unclosed cycle")
        points = 3 + 2*e*z
        if self.n <= 9:
            counts = Counter(self.mul(y, y) ^ y for y in range(self.q))
            direct = 1 + sum(counts[self.power(x, m)] for x in range(self.q))
            require(points == direct, ("direct count", m, points, direct))
        return points


def power_sum(first, norm, n):
    a, b = 2, first
    for _ in range(n):
        a, b = b, first*b - norm*a
    return a


def check_counts():
    for f in (3, 6, 9, 12, 21):
        field = Field(f)
        counts = {1: field.q+1, 7: field.count(7), 49: field.count(49)}
        print(f"F_2^{f}, modulus {field.modulus:#x}, C7={counts[7]}, C49={counts[49]}")
        for m, d in [(7, 3), (49, 21)]:
            # Removing nonprimitive characters means subtracting the quotient
            # curve trace. For m=7 the quotient has genus zero.
            actual = counts[m//7]-counts[m]
            first = 2**((d-1)//2)
            expected = d*power_sum(first, 2**d, f//d) if f % d == 0 else 0
            require(actual == expected, ("trace mismatch", m, f, actual, expected))
            if f == d:
                change = -power_sum(1, 2, f)
                print(f"  m={m}: primitive trace={actual}, middle A={-actual//d}, "
                      f"middle B={change:+d}, leading={2**d}")
                require(change % 2 and actual//d % 2 == 0, "middle terms agree mod 2")


def check_orbits():
    rows = 0
    for a in range(1, 5):
        m = 7**a
        d = 3*7**(a-1)
        for sign in (1, -1):
            j, residues = sign % m, []
            while True:
                residues.append(j)
                j = (2*j) % m
                if j == sign % m:
                    break
            require(len(residues) == d and len(set(residues)) == d, "orbit length")
            c = sum(2*x > m for x in residues)
            require(c == (d-sign)//2 and gcd(c, d) == 1, "half count")
            for h in range(a+1):
                r = m//(7**h)
                old = Counter(x % r for x in residues)
                for f in (1, 2, 3, 6, 7, 14, 21, 49, 63, d, d*7):
                    if r == 1:
                        require(list(old) == [0], "remaining inertia")
                        continue
                    stride = pow(2, f, r)
                    j, length = 1, 0
                    while True:
                        j = (j*stride) % r
                        length += 1
                        if j == 1:
                            break
                    mu = old[sign % r]
                    require(set(old.values()) == {mu}, "nonconstant fibre")
                    # The first possible rational multiplicity is extracted
                    # here from the determinant integrality test, independently
                    # of the direct computation of the Frobenius orbit length.
                    first = d//gcd(d, mu*f*c)
                    require(first == length, (m, r, f, first, length))
                    rows += 1
    print(f"{rows} orbit and base-change cases passed")


if __name__ == "__main__":
    check_counts()
    check_orbits()
