#!/usr/bin/env python3
"""Compile each supplement after its direct imports and store the full Lean log."""
from __future__ import annotations

import heapq
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / ".lake/build/lib/lean/checks"
LOG = ROOT / ".lake/verification"


def check(name: str, env: dict[str, str]) -> None:
    target = OUT / name
    cmd = ["lean", "-DwarningAsError=true", "-s65536",
           "-o", str(target.with_suffix(".olean").relative_to(ROOT)),
           "-i", str(target.with_suffix(".ilean").relative_to(ROOT)),
           f"checks/{name}.lean"]
    log = LOG / f"{name}.txt"
    with log.open("wb") as out:
        st = subprocess.run(cmd, cwd=ROOT, env=env, stdout=out, stderr=subprocess.STDOUT)
    if st.returncode != 0:
        print(log.read_text(encoding="utf8"), file=sys.stderr)
        raise SystemExit("Compilation failed in " + name)
    print("Checked " + name + ".lean", flush=True)


def main():
    jobs = int(os.environ.get("VERIFY_JOBS", "1"))
    if jobs < 1:
        raise SystemExit("VERIFY_JOBS must be a positive integer")
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    order = re.search(r"^modules=\(([^)]+)\)$", (ROOT/"verify.sh").read_text(), re.M)[1].split()
    if len(order) != len(set(order)) or not order:
        raise SystemExit("Invalid module order")
    # Every dependency is in the source tree checked by scan.py. Even if
    # earlier builds exist, none of the listed modules are skipped.
    waiting = {}
    users = {n: [] for n in order}
    ids = {n: i for i, n in enumerate(order)}
    ready = []
    for name in order:
        src = (ROOT / "checks" / (name + ".lean")).read_text(encoding="utf8")
        deps = set(re.findall(r"^import checks\.(\w+)$", src, re.M))
        for d in deps:
            if ids[d] >= ids[name]:
                raise SystemExit("Import order mismatch in " + name)
            users[d].append(name)
        waiting[name] = len(deps)
        if not deps:
            heapq.heappush(ready, ids[name])
    print(f"Compiling {len(order)} supplements, up to {jobs} at once", flush=True)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        running = {}
        finished = set()
        while ready or running:
            while ready and len(running) < jobs:
                name = order[heapq.heappop(ready)]
                running[pool.submit(check, name, env)] = name
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for f in done:
                f.result()
                name = running.pop(f)
                finished.add(name)
                for nxt in users[name]:
                    waiting[nxt] -= 1
                    if waiting[nxt] == 0:
                        heapq.heappush(ready, ids[nxt])
        if finished != set(order):
            raise SystemExit("Incomplete dependency traversal")
    print(f"Supplementary modules compiled = {len(finished)}")


if __name__ == "__main__":
    main()
