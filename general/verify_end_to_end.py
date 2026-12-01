"""Build GhafariWanless.conjecture3 in isolation and audit its transitive axioms."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

GENERAL = Path(__file__).resolve().parent
PROJECT = GENERAL.parent
EXTENSION = GENERAL / "extension"
SMALL = GENERAL / "small"
THEOREM = "GhafariWanless.conjecture3"
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


def toolchain_executable(requested):
    # Resolve the project-pinned toolchain before leaving the directory that
    # contains lean-toolchain. An elan proxy may use a different default in /tmp.
    executable = shutil.which(str(requested)) or os.path.abspath(requested)
    prefix = subprocess.check_output([executable, "--print-prefix"], cwd=PROJECT,
                                     encoding="utf-8").strip()
    return Path(prefix) / "bin" / ("lean.exe" if os.name == "nt" else "lean")


def verify(lean, build):
    # All non-standard imports come from this invocation's newly compiled files.
    env = dict(os.environ, LEAN_PATH=str(build))
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if not version.startswith("Lean (version 4.19.0,"):
        raise ValueError(f"Expected Lean 4.19.0, found {version}")
    print(version, flush=True)

    def compile_source(source):
        subprocess.run([lean, "-o", build / (source.stem + ".olean"), source.name],
                       cwd=source.parent, env=env, check=True)
        return source.stem

    families = (17, 19, 20, 21, 22, 23, 24, 26)
    subprocess.run([sys.executable, "-B", EXTENSION / "generate_family_slots.py", "--check"],
                   cwd=PROJECT, check=True)
    for generator in (SMALL / "lean_certificates.py", EXTENSION / "witness_tracks.py"):
        subprocess.run([sys.executable, "-B", generator, build], cwd=PROJECT, check=True)

    for source in (PROJECT / "LatinCert.lean", EXTENSION / "FinitePerm.lean",
                   SMALL / "SmallReflection.lean"):
        compile_source(source)
    finite = [PROJECT / "X28.lean", PROJECT / "N30.lean"] + [
        build / f"SmallOrder{n}.lean" for n in range(32, 101, 2)]
    # The small-order checks can run in pairs.
    with ThreadPoolExecutor(max_workers=2) as pool:
        for name in pool.map(compile_source, finite):
            print(f"Lean checked {name}", flush=True)
    compile_source(build / "SmallOrders.lean")
    print("Lean checked all 37 even orders from 28 through 100.", flush=True)

    for name in ("BandLatin", "FamilySquareSlots", "FamilySquare", "FamilySquareLatin",
                 "OrderCoverage", "Intersection", "IntersectionDigits", "IntersectionFamily",
                 "WitnessTracks", "WitnessCells", "WitnessAssembly"):
        compile_source(EXTENSION / (name + ".lean"))
    # Each witness reduction can use several GiB. Build one family at a time.
    for b in families:
        name = compile_source(build / f"WFamily{b}.lean")
        print(f"Lean checked {name} at every natural parameter.", flush=True)
    compile_source(PROJECT / "GhafariWanless.lean")

    audit_source = f"""import GhafariWanless
open LatinCert
example (n : Nat) (hn : 28 ≤ n) (he : n % 2 = 0) :
    ∃ s : Square n, IsLatin s ∧ PairwiseIntersect s ∧ NoPinned s :=
  {THEOREM} n hn he
#print axioms {THEOREM}
"""
    audit = subprocess.check_output([lean, "--stdin"], input=audit_source, encoding="utf-8",
                                    cwd=build, env=env)
    match = re.search(rf"'{re.escape(THEOREM)}' depends on axioms:\s*\[([^\]]*)\]", audit)
    if not match:
        if f"'{THEOREM}' does not depend on any axioms" not in audit:
            raise ValueError(f"Missing axiom report for {THEOREM}: {audit}")
    else:
        axioms = {s.strip() for s in match.group(1).split(",") if s.strip()}
        if axioms - ALLOWED_AXIOMS:
            raise ValueError(f"Unexpected axioms in {THEOREM}: {axioms - ALLOWED_AXIOMS}")
    print(f"Verified the statement and axiom dependencies of {THEOREM}.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=shutil.which("lean"), help="Lean 4.19.0 executable")
    parser.add_argument("--export-oleans", type=Path,
                        help="copy the checked modules to a Lean library directory (used by Lake)")
    args = parser.parse_args()
    if not args.lean:
        parser.error("pass --lean /path/to/lean or put Lean 4.19.0 on PATH")
    lean = toolchain_executable(args.lean)
    with tempfile.TemporaryDirectory(prefix="ghafari-wanless-lean-") as temporary:
        build = Path(temporary)
        verify(lean, build)
        if args.export_oleans:
            args.export_oleans.mkdir(parents=True, exist_ok=True)
            modules = sorted(build.glob("*.olean"), key=lambda f: f.stem == "GhafariWanless")
            for module in modules:
                # Never expose a half-written binary to a reader or a second build.
                with tempfile.NamedTemporaryFile(dir=args.export_oleans, delete=False) as staged:
                    with module.open("rb") as source:
                        shutil.copyfileobj(source, staged)
                os.replace(staged.name, args.export_oleans / module.name)


if __name__ == "__main__":
    main()
