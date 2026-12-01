"""Regenerate/check the literal core data and compile both core modules into an empty directory."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

from core_data import render

DIRECTORY = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, default=DIRECTORY.parents[1] /
                        ".tools/lean-4.19.0-darwin_aarch64/bin/lean")
    args = parser.parse_args()
    lean = args.lean.resolve()
    cores = json.loads((DIRECTORY / "cores.json").read_text())
    if render(cores) != (DIRECTORY / "CoreData.lean").read_text():
        raise SystemExit("CoreData.lean differs from cores.json")
    accepted = {"propext", "Quot.sound", "Classical.choice"}
    with tempfile.TemporaryDirectory() as fresh:
        env = dict(os.environ, LEAN_PATH=fresh)
        for name in ("CoreData", "CoreArithmetic"):
            subprocess.run([str(lean), "-o", str(Path(fresh) / (name+".olean")), name+".lean"],
                           cwd=DIRECTORY, env=env, check=True)
        names = ["Aff.strict_sound", "Aff.reduce_sound", "Aff.residue_sound", "squareDelta_sound",
                 "windows_checked"] + [f"case{sum(core['sizes'])}_checked" for core in cores]
        command = "import CoreArithmetic\n" + "".join(
            f"#print axioms LatinExtension.Core.{n}\n" for n in names)
        audit = subprocess.run([str(lean), "--stdin"], input=command, text=True, capture_output=True,
                               cwd=DIRECTORY, env=env, check=True).stdout
        for line in audit.splitlines():
            if "depends on axioms: [" in line:
                axioms = line.split("depends on axioms: [", 1)[1].removesuffix("]").split(", ")
                if not set(axioms) <= accepted:
                    raise SystemExit(f"Unexpected axiom: {line}")
        if not all(f"'LatinExtension.Core.{n}'" in audit for n in names):
            raise SystemExit(f"Incomplete axiom report: {audit}")
        print(audit, end="")


if __name__ == "__main__":
    main()
