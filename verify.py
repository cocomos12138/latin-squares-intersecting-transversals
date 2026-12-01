"""Replay the two positive certificates and the paper's negative control."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from check_instance import check, check_transversals, latin_order, read_rows, structural_bound
from lean_instance import render

PROJECT = Path(__file__).resolve().parent
DATA = PROJECT / "data"
PORTABLE_LEAN = PROJECT / ".tools/lean-4.19.0-darwin_aarch64/bin/lean"


def python_checks():
    for name in ("X28", "N30"):
        input_file = DATA / (name + ".json")
        instance = json.loads(input_file.read_text())
        if name == "X28":
            reference = {"square": read_rows(DATA / "X28.txt"),
                         "transversals": read_rows(DATA / "X28.witnesses.txt")}
            if instance != reference:
                raise ValueError("X28.json differs from the transcribed paper data")
        if render(instance, name) != (PROJECT / (name + ".lean")).read_text():
            raise ValueError(f"{name}.lean differs from the JSON rendering")
        result = check(instance)
        bounds = result["bounds"]
        print(f"{name}: Latin, {result['witnesses']} valid transversals, empty intersection; "
              f"disjoint pair would require {bounds['two_transversal_lower']} "
              f"but can reach at most {bounds['disjoint_pair_upper']}")
        print(f"  {input_file.name} SHA-256 {hashlib.sha256(input_file.read_bytes()).hexdigest()}")
    square = read_rows(DATA / "G30.txt")
    witnesses = read_rows(DATA / "G30.disjoint.txt")
    if latin_order(square) != 30 or len(witnesses) != 2 or check_transversals(square, witnesses):
        raise ValueError("G30 fails to exhibit two disjoint transversals")
    if any(structural_bound(square, sign)["pairwise_certified"] for sign in (1, -1)):
        raise ValueError("the negative control was incorrectly accepted")
    print("G30: Latin; the two transversals in the reference are disjoint (negative control)")


def kernel_checks(lean):
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    print(version, flush=True)
    # Build all three source files afresh. Do not import previously built project modules.
    with tempfile.TemporaryDirectory(prefix="latin-square-lean-") as build:
        env = dict(os.environ, LEAN_PATH=build)
        for name in ("LatinCert", "X28", "N30"):
            run = subprocess.run(
                [lean, "-o", str(Path(build) / (name + ".olean")), name + ".lean"],
                cwd=PROJECT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            print(run.stdout, end="", flush=True)
            run.check_returncode()
            if name == "LatinCert":
                continue
            lines = run.stdout.replace("\n", " ")
            decl = re.escape(name + ".exists_square")
            match = re.search(r"'" + decl + r"' depends on axioms:\s*\[([^\]]*)\]", lines)
            if not match:
                if f"'{name}.exists_square' does not depend on any axioms" in lines:
                    continue
                raise ValueError(f"missing axiom report for {name}")
            axioms = {entry.strip() for entry in match.group(1).split(",") if entry.strip()}
            unexpected = axioms - {"propext", "Classical.choice", "Quot.sound"}
            if unexpected:
                raise ValueError(f"{name} uses unexpected axioms: {unexpected}")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--python-only", action="store_true")
    cli.add_argument("--lean", help="path to a Lean 4.19.0 executable")
    args = cli.parse_args()
    python_checks()
    if not args.python_only:
        executable = args.lean or (str(PORTABLE_LEAN) if PORTABLE_LEAN.is_file()
                                   else shutil.which("lean"))
        if not executable:
            cli.error("Lean executable missing; pass --lean PATH or use --python-only")
        kernel_checks(executable)
