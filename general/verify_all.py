"""Replay the integer certificates, the affine checks and the included Lean modules."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from verify_end_to_end import toolchain_executable


GENERAL = Path(__file__).resolve().parent
PROJECT = GENERAL.parent
EXTENSION = GENERAL / "extension"
PORTABLE_LEAN = PROJECT / ".tools/lean-4.19.0-darwin_aarch64/bin/lean"


def run(script, *args):
    subprocess.run([sys.executable, str(script), *args], check=True, cwd=PROJECT)


def check_order_coverage():
    core_sizes = [sum(row["sizes"]) for row in json.loads((EXTENSION / "cores.json").read_text())]
    first = sorted(2*b + 16*4 for b in core_sizes)
    if len(first) != 8 or {n % 16 for n in first} != set(range(0, 16, 2)):
        raise ValueError("the infinite families miss or repeat an even residue class")
    last_excluded = max(n - 16 for n in first)
    records = json.loads((GENERAL / "small" / "certificates.json").read_text())
    certified_small = {28, 30} | {entry["n"] for entry in records}
    if set(range(28, last_excluded + 1, 2)) - certified_small:
        raise ValueError("there is a gap between the small and infinite constructions")
    print(f"Coverage: all even n >= 28; infinite progressions alone cover every even n >= {last_excluded+2}.", flush=True)


def check_lean(executable):
    run(PROJECT / "verify.py", "--python-only")
    with tempfile.TemporaryDirectory(prefix="latin-family-lean-") as build:
        env = dict(os.environ, LEAN_PATH=build)
        subprocess.run([str(executable), "-o", str(Path(build) / "Bulk.olean"), "Bulk.lean"],
                       cwd=EXTENSION, check=True, env=env)
        print("Lean checked Bulk.lean", flush=True)
    run(EXTENSION / "verify_core_lean.py", "--lean", str(executable))
    run(GENERAL / "verify_end_to_end.py", "--lean", str(executable))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--python-only", action="store_true")
    parser.add_argument("--lean", type=Path, help="Lean 4.19.0 executable")
    options = parser.parse_args()
    if options.python_only:
        run(PROJECT / "verify.py", "--python-only")
    else:
        lean = options.lean or (PORTABLE_LEAN if PORTABLE_LEAN.is_file() else shutil.which("lean"))
        if not lean:
            parser.error("use --lean for a Lean 4.19.0 executable or --python-only")
        check_lean(toolchain_executable(lean))
    run(GENERAL / "small" / "small.py")
    run(EXTENSION / "check_family.py")
    check_order_coverage()
    # Smoke-test the public evaluator against explicit rows/columns in each residue class.
    for n in range(102, 118, 2):
        run(EXTENSION / "instance.py", "check", str(n), "--full")
    run(EXTENSION / "instance.py", "check", "10002")
    run(GENERAL / "templates" / "odd_family.py")
    run(GENERAL / "analytic" / "check_even.py")
    run(GENERAL / "subgroup.py", "336", "337", "341")
    print("All requested checks passed.", flush=True)


if __name__ == "__main__":
    main()
