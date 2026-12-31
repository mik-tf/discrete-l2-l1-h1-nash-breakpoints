#!/usr/bin/env python3
"""Run all verification checks for discrete-l2-l1-h1-nash-breakpoints."""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CODE = ROOT / "code"


def main() -> int:
    r_py = subprocess.run([sys.executable, "-B", str(CODE / "verify.py")])
    if r_py.returncode != 0:
        return r_py.returncode
    print("ALL PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
