"""Replay the finite checks in isolation, including planted faults and controls."""

import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


def run(directory, *args, status=0, markers=()):
    result = subprocess.run(
        [sys.executable, "verify.py", *args], cwd=directory,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=120,
    )
    print(result.stdout, end="")
    if result.returncode != status or any(m not in result.stdout for m in markers):
        raise SystemExit(f"{directory.name} {args} failed checks (exit {result.returncode})")


def check_packet(packet):
    print(f"\nChecking {packet.name}", flush=True)
    expected = json.loads((packet / "constants.json").read_text())
    proof = (packet / "proof.md").read_text()
    entries = re.findall(r"<!-- const:(\w+) -->(.*?)<!-- /const -->", proof)
    if {key for key, _ in entries} != set(expected["constants"]):
        raise SystemExit(f"Missing or unknown constants in {packet}")
    for key, value in entries:
        if expected["constants"][key] != value:
            raise SystemExit(f"Incorrect {key} in {packet}")
    with tempfile.TemporaryDirectory() as work:
        copy = shutil.copytree(packet, Path(work) / packet.name)
        manifest = copy / "constants.json"
        manifest.unlink()
        sos = "certificate" in expected
        args = ["--write-constants", manifest.name] if sos else []
        run(copy, *args)
        if json.loads(manifest.read_text()) != expected:
            raise SystemExit(f"Constants or hashes differ for {packet}")
        run(copy, "--self-test", status=10 if sos else 0,
            markers=("VIOLATION:", "CONTROL_OK"))


if __name__ == "__main__":
    root = Path(__file__).resolve().parent
    for name in ("transfer", "caseB", "threshold", "obstructions", "caseB_sos", "caseB_n7_sos"):
        check_packet(root / "research" / "packets" / f"128_c28_{name}")
    print("All six Gate-0 packets passed")
