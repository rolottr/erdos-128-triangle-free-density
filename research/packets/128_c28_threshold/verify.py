"""Check the seven-anchor tree using integer arithmetic only."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

DIGEST = "222d16500f3fc1a2f5e89cc46fefbb81bb824a39a6d05921f6b9b8ffaa5e95fb"
CYCLE = {(i, (i + 1) % 5) for i in range(5)}
PROFILES = [s for s in range(128) if all(
    not (s >> i & 1 and s >> j & 1) for i, j in CYCLE)]


def need(ok, what, evidence):
    if not ok:
        print("VIOLATION:", what, evidence)
        raise SystemExit(10)


def nat(x):
    return type(x) is int and x >= 0


def orient(edges, degrees):
    if not edges:
        return sum(degrees) > 0
    for j in edges[0]:
        if degrees[j]:
            rest = degrees.copy()
            rest[j] -= 1
            if orient(edges[1:], rest):
                return True
    return False


def check(node, yes, no, records, plant):
    a, b, t = node
    if nat(a):
        need(a in PROFILES and a not in yes + no, "branch", (a, yes, no))
        check(b, yes, no + [a], records, plant)
        check(t, yes + [a], no, records, plant)
        return
    need(len(a) == 7 and all(map(nat, a)) and sum(a) > 0, "strict degrees", a)
    for i, j, k in b:
        need(i in range(7) and j in range(7) and nat(k) and
             (i, j) not in CYCLE and (j, i) not in CYCLE, "nonedge", (i, j, k))
    for f, u, js in t:
        need(f in yes and nat(u), "witness", (f, u))
        need(all(j in range(7) and nat(k) and not (f >> j & 1)
                 for j, k in js) and sum(k for j, k in js) <= u, "terms", js)
    edges = [(i, j) for i, j, k in b for _ in range(k)]
    need(orient(edges, a), "directed pairing", (a, b))
    deg = sum(a) + sum(u for f, u, js in t)
    caps = sum(k for i, j, k in b) + sum(k for f, u, js in t for j, k in js)
    need(caps > 0 and 2 * (deg - caps) <= 3 * caps, "degree deficit", (deg, caps))
    limit = 3 * deg - 5 * caps
    if plant and not records:
        limit -= 1
    margins = []
    for s in PROFILES:
        if s in no:
            continue
        value = sum(k for i, k in enumerate(a) if (s >> i) & 1)
        value -= sum(k for i, j, k in b if s & ((1 << i) | (1 << j)))
        for f, u, js in t:
            value += max(x * u - sum(k for j, k in js if x or (s >> j) & 1)
                         for x in (0, 1) if not x or not (s & f))
        margin = limit - 10 * value
        need(margin >= 0, "score", (len(records), s, margin))
        margins.append(margin)
    records.append((len(margins), min(margins)))


def main():
    data = Path(__file__).with_name("dual.json").read_bytes()
    need(hashlib.sha256(data).hexdigest() == DIGEST, "digest", DIGEST)
    if "--self-test" in sys.argv:
        fault = subprocess.run([sys.executable, __file__, "--plant"], capture_output=True, text=True)
        need(fault.returncode == 10 and "VIOLATION: score" in fault.stdout, "control", fault.returncode)
        print(fault.stdout.strip())
    records = []
    check(json.loads(data), [50, 69], [], records, "--plant" in sys.argv)
    need(len(records) == 31, "leaves", len(records))
    if "--self-test" in sys.argv:
        print("CONTROL_OK")
        return
    constants = {"threshold": "3/10", "leaves": str(len(records)), "profiles": str(len(PROFILES))}
    print(json.dumps(constants, sort_keys=True))
    print("checked pairs", sum(c for c, m in records), "minimum integer margin", min(m for c, m in records))
    print("Every leaf has a strict directed term and can absorb the degree deficit.")
    receipt = {"script": "verify.py", "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
               "constants": constants}
    Path(__file__).with_name("constants.json").write_text(json.dumps(receipt, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
