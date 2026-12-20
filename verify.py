"""Exact checks for Improving the leading constant in the Zarankiewicz problem."""

from fractions import Fraction as Q
from math import comb, factorial, isqrt, prod


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def evaluate(a, x):
    return sum(c * x**j for j, c in enumerate(a))


def interval(a, lo, hi):
    return (
        sum(c * (lo if c >= 0 else hi) ** j for j, c in enumerate(a)),
        sum(c * (hi if c >= 0 else lo) ** j for j, c in enumerate(a)),
    )


def poisson(values):
    # Newton coefficients from the values on 0 through the degree.
    out = []
    while values:
        out.append(Q(values[0], factorial(len(out))))
        values = [y - x for x, y in zip(values, values[1:])]
    return out


def transform(nodes):
    return poisson([prod(i - z for z in nodes) for i in range(len(nodes) + 1)])


def charlier_coeffs(a, j):
    return [comb(k, j) * a[k] for k in range(j, len(a))]


def certify(nodes, L, poly, lo, hi, weights=None):
    check(transform(nodes) == poly, (nodes, "Poisson transform"))
    check(all(prod(i - z for z in nodes) <= 0 for i in range(L + 1)), "sign")
    check(evaluate(poly, lo) < 0 < evaluate(poly, hi), "root")
    for j in range(1, len(poly)):
        check(interval(charlier_coeffs(poly, j), lo, hi)[0] > 0, ("coefficient", j))
    for k, z in enumerate(nodes):
        others = [u for u in nodes if u != z]
        denom = prod(z - u for u in others)
        a = [c / denom for c in transform(others)]
        left, right = interval(a, lo, hi)
        check(left > 0, ("weight", z))
        if weights is not None:
            check(
                Q(weights[k], 1000) < left <= right < Q(weights[k] + 1, 1000),
                ("printed interval", z),
            )


def cubic(L):
    g = L - isqrt(4 * L - 1)
    return (g, g + 1, L), [-L * g * (g + 1), g * (2 * L + g - 1), 2 - L - 2 * g, 1]


def table():
    rows = [
        (1316074, 1289383, 1275961),
        (1414214, 1372691, 1369576),
        (1495349, 1444536, 1439002),
        (1565085, 1508015, 1503296),
        (1626577, 1565085, 1565085),
    ]
    print("s  Furedi   Charlier  integer")
    for L, row in enumerate(rows, 5):
        nodes, a = cubic(L)
        for j, r in enumerate(row):
            lo, hi = [Q(2 * r + k, 2000000) ** 4 for k in (-1, 1)]
            if j == 0:
                check(lo < L - 2 < hi, (L, j))
            elif j == 1:
                check(hi < L and (L - hi) ** 2 < L < (L - lo) ** 2, (L, j))
            else:
                check(evaluate(a, lo) < 0 < evaluate(a, hi), (L, j))
                check(3 * lo + a[2] > 0, "largest root")
        print(L + 1, *(f"{v // 10**6}.{v % 10**6:06d}" for v in row))
    nodes, a = cubic(6)
    certify(nodes, 6, a, Q("3.518392308996"), Q("3.518392308997"))
    check(Q("3.518392308997") < Q("3.518392309") < Q("1.369576") ** 4, "strict bound")
    print("Cubic at s=7: root, signs, coefficients and dual weights OK")


def quintic():
    a = [-320, 320, -160, 50, -10, 1]
    certify(
        (1, 2, 4, 5, 8),
        8,
        a,
        Q("3.373345230669"),
        Q("3.373345230670"),
        [228, 148, 455, 103, 63],
    )
    check(
        [evaluate(charlier_coeffs(a, j), 3) for j in range(6)]
        == [-17, 35, 20, 20, 5, 1],
        "first shifted expansion",
    )
    b = [-360, 360, -180, 56, -11, 1]
    certify((1, 2, 4, 5, 9), 9, b, Q("4.099989710024"), Q("4.099989710025"))
    check(
        [evaluate(charlier_coeffs(b, j), 4) for j in range(6)]
        == [-8, 72, 76, 40, 9, 1],
        "second shifted expansion",
    )
    print(
        "Quintics at s=9,10: roots, signs, expansions, coefficients and dual weights OK"
    )


def shift_check():
    count = 0
    for L in range(5, 201):
        (g, _, _), p = cubic(L)
        r = L - g
        check(r * r < 4 * L <= (r + 1) ** 2, (L, "g"))
        for k in range(9):
            q = transform((*range(k), k + g, k + g + 1, k + L))
            check(q == [0] * k + p, (L, k, "shift"))
            count += 1
    print(count, "shifted cubic identities OK")


def local_barrier():
    for k, expected in enumerate([Q(1, 2), 0, 0, Q(1, 3), 0, Q(1, 5)]):
        partial = sum(Q((-2) ** j, factorial(j)) for j in range(k))
        check(partial + Q((-2) ** k, 2 * factorial(k)) == expected, ("base cases", k))
    check(sum(Q((-2) ** j, factorial(j)) for j in range(6)) == Q(1, 15), "degree five")
    for s in range(3, 201):
        mass = 1 - Q(1, s - 1)
        check(
            mass * (s - 1) == s - 2 and mass * (s - 1) * (s - 2) == (s - 2) ** 2,
            ("t=3", s),
        )
    for t in range(3, 41):
        for x in (1, 2):
            moments = [x**j for j in range(t)]
            if x == 2:
                moments.append(2 ** (t - 1))
            probs = [
                sum(
                    Q((-1) ** (j - i) * comb(j, i) * moments[j], factorial(j))
                    for j in range(i, len(moments))
                )
                for i in range(len(moments))
            ]
            check(min(probs) >= 0 and sum(probs) == 1, ("distribution", t, x))
            for j in range(t):
                check(
                    sum(w * comb(i, j) * factorial(j) for i, w in enumerate(probs))
                    == x**j,
                    ("moment", t, x, j),
                )
    print("Local obstructions at t=3 through s=200 and at s=t,t+1 through t=40 OK")


if __name__ == "__main__":
    table()
    quintic()
    shift_check()
    local_barrier()
