"""Finite facts for the Case B rigidity argument, in the X,Y,U,Z labelling."""
import hashlib
from itertools import combinations
import json
from pathlib import Path
import subprocess
import sys


def need(ok, name, witness):
    if not ok:
        print("VIOLATION:", name, witness)
        raise SystemExit(10)


def graph():
    # 0..4 X, 5..9 Y, 10..14 U, 15 Z.
    neighbors = [set() for _ in range(16)]
    for i in range(5):
        for u, v in [(i, (i+1)%5), (10+i, 10+(i+2)%5), (i, 10+i), (5+i, 15),
                     (i, 5+(i-1)%5), (i, 5+(i+1)%5),
                     (5+i, 10+(i+2)%5), (5+i, 10+(i-2)%5)]:
            neighbors[u].add(v)
            neighbors[v].add(u)
    return neighbors


def check_half(nbr, cap):
    half = (0, 2, 5, 7, 8, 9, 13, 14)
    count = sum(x in nbr[y] for x, y in combinations(half, 2))
    need(len(half) == 8 and 256*count <= cap*16**2, "half-cost", (half,count,cap))
    return count


def check_model(nbr):
    labels = set(range(16))
    for i in labels:
        need(len(nbr[i]) == 5 and i not in nbr[i], "degree", i)
        for j in labels-{i}:
            need((j in nbr[i]) == (i in nbr[j]), "symmetry", (i,j))
            need(len(nbr[i] & nbr[j]) == (0 if j in nbr[i] else 2), "codegree", (i,j))
    cycles = []
    for c in combinations(range(16),5):
        if all(len(nbr[i].intersection(c)) == 2 for i in c):
            dark = sorted(j for j in labels if nbr[j].isdisjoint(c))
            need(len(dark) == 1, "unique dark", c)
            cycles.append((c,dark[0]))
    need(len(cycles) == 192, "pentagon count", len(cycles))
    sizes = [0]*17
    witnesses = []
    for mask in range(1<<16):
        support = [i for i in range(16) if mask >> i & 1]
        if any(j in nbr[i] for i,j in combinations(support,2)):
            continue
        sizes[len(support)] += 1
        witness = next((p for p in cycles if set(support).isdisjoint(p[0])), None)
        need(witness is not None, "cycle avoiding support", support)
        witnesses.append((mask,witness))
    need(sizes == [1,16,80,160,120,16]+[0]*11, "independent profile counts", sizes)
    print("cycle-witness sha256", hashlib.sha256(json.dumps(witnesses).encode()).hexdigest())
    return len(witnesses)


def margins():
    # Let e=5-16*delta. Multiply each strict margin at e=1/13 by 13.
    # Each expression a-b*e is positive throughout [0,1/13).
    for name,a,b in [("intersect dark nonneighbors",1,13), ("single-cell bound",1,13),
                     ("propagate",1,13), ("overlap",4,52), ("spill",2,10)]:
        need(a > 0 and b >= 0 and 13*a >= b, "endpoint", name)
    print("threshold 4/13 = 0.307692307692..., strict endpoint margin 0 (0.000000)")


def main():
    nbr = graph()
    if "--plant" in sys.argv:
        check_half(nbr,3)
        return
    if "--self-test" in sys.argv:
        result = subprocess.run([sys.executable,__file__,"--plant"],capture_output=True,text=True)
        if result.returncode != 10 or "VIOLATION: half-cost" not in result.stdout:
            raise SystemExit("missed tightened cap")
        print(result.stdout.strip())
        check_half(nbr,4)
        print("CONTROL_OK")
        return
    count = check_half(nbr,4)
    num = check_model(nbr)
    margins()
    data = {"threshold":"4/13","profiles":str(num),"edges":str(count)}
    print(json.dumps(data,sort_keys=True))
    print("4/256 = 0.015625, margin to 1/50 = 0.004375")
    payload = {"script":"verify.py","script_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
               "constants":data}
    Path(__file__).with_name("constants.json").write_text(json.dumps(payload,sort_keys=True)+"\n")


if __name__ == "__main__":
    main()
