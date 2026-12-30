"""Exact local tests on two residual examples and the thinning coefficients."""

from fractions import Fraction as Q
import hashlib
from itertools import combinations
import json
from pathlib import Path
import subprocess
import sys


def need(ok, what, evidence):
    if not ok:
        print("VIOLATION:", what, evidence)
        raise SystemExit(10)


def inspect(n, generators, half, cap, target_alpha, case_b):
    vertices = set(range(n))
    neighbors = [{(v + step) % n for g in generators for step in (g, -g)}
                 for v in range(n)]

    def edges(s):
        return sum(len(neighbors[v] & s) for v in s) // 2

    def alpha(s):
        if not s:
            return 0
        x = min(s)
        return max(1 + alpha(s - {x} - neighbors[x]), alpha(s - {x}))

    need(half <= vertices and len(half) == n // 2 and edges(half) <= cap,
         "half-cost", (n, edges(half), cap))
    need(50 * cap <= n*n, "half bound", n)
    # Translation acts transitively on the vertices. Every nonempty set
    # has a translate containing zero, with the same induced edge count.
    best = min(edges({0, *t}) for t in combinations(range(1, n), n // 2 - 1))
    need(best == cap, "minimum", (n, best, cap))
    independence = alpha(vertices)
    need(independence == target_alpha and 5 * independence < 2*n and n < 10000,
         "independence and coloring", (n, independence))
    need(400 * edges(vertices) > 37 * n*n, "global density", n)
    gaps, margins, unions = [], [], []
    for x, a in enumerate(neighbors):
        need(x not in a and all(x in neighbors[y] for y in a), "simple", x)
        need(edges(a) == 0, "triangle", x)
        second = set().union(*(neighbors[y] for y in a))
        need(edges(second) > 0, "second neighborhood", x)
        for y, b in enumerate(neighbors):
            if y != x and y not in a:
                need(a & b, "saturation", (x, y))
                unions.append(len(a | b))
                if a != b:
                    gaps.append(len(a - b))
            for s in (a | b, vertices - (a | b)):
                if 2*len(s) >= n:
                    margins.append(50 * edges(s) - 4 * len(s)**2)
    need(min(margins) > 0, "pair test", min(margins))
    need(n <= 5 * max(gaps) and 5 * min(gaps) != n, "gaps", gaps[:10])
    need((2*max(unions) <= n) == case_b, "case", max(unions))
    if case_b:
        need(10 * min(map(len, neighbors)) == 3*n, "minimum degree", n)
        cycle = [0, 2, 4, 9, 14]
        need(all(cycle[i-1] in neighbors[v] for i, v in enumerate(cycle)), "cycle", cycle)
        dark = vertices - set().union(*(neighbors[v] for v in cycle))
        need({1, 13} <= dark and 1 not in neighbors[13] and neighbors[1] != neighbors[13],
             "dark nontwins", sorted(dark))
    else:
        need(5 * max(gaps) > n, "strict gap", n)
    print(n, "degree", len(neighbors[0]), "alpha", independence,
          "gaps", sorted(set(gaps)), "minimum pair slack", min(margins),
          "max nonedge union", max(unions), "half minimum", best)
    return best


def main():
    if "--self-test" in sys.argv:
        fault = subprocess.run([sys.executable, __file__, "--plant"], capture_output=True, text=True)
        need(fault.returncode == 10 and "VIOLATION: half-cost" in fault.stdout,
             "fault not detected", fault.returncode)
        print(fault.stdout.strip())
    a = inspect(11, (1, 3), {0, 2, 4, 6, 8}, 0 if "--plant" in sys.argv else 1, 4, False)
    b = inspect(20, (2, 5, 6), {i for i in range(20) if i % 4 < 2}, 5, 6, True)
    remove = Q(159, 1000)
    densities = [Q(k, 100000) for k in (18500, 17839, 17202, 16588, 16000)]
    for c, d, num in zip(densities, densities[1:], (3700, 3568, 3440, 3350)):
        t = Q(num, 10000)
        need(t <= 1 and d >= 0 and (t+2*d)**2 <= 4*(2+d)*(d-(1-t)*c),
             "first quadratic", t)
        need((remove*t+c-d*(1-remove)**2)**2 <= 8*remove**2*t*c, "second quadratic", t)
    need(2*(1-remove)**4 >= 1, "mass", remove)
    if "--self-test" in sys.argv:
        print("CONTROL_OK")
        return
    constants = {"first": str(a), "second": str(b), "cutoff": str(densities[0] / 2)}
    print(json.dumps(constants, sort_keys=True))
    script = Path(__file__)
    result = {"script": script.name, "script_sha256": hashlib.sha256(script.read_bytes()).hexdigest(),
              "constants": constants}
    script.with_name("constants.json").write_text(json.dumps(result, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
