#!/usr/bin/env python3
"""Recompute Table 1 of stable_1222 and compare all 1,002 nodes to Lean."""
import argparse
import hashlib
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / 'checks'))
import certify

if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("tex", type=Path, nargs="?", default=ROOT.parent / "stable_1222.tex")
    args = p.parse_args()
    certify.TEX = args.tex.resolve()
    if hashlib.sha256(certify.TEX.read_bytes()).hexdigest() != "fe2de7c6d217e70aaea309a7084b4fb7b039335d5d5b99fd6d4833149ec542c6":
        raise SystemExit("Input SHA-256 differs from stable_1222.tex")
    certify.main()
