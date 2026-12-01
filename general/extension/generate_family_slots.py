"""Render the finite assignments of core rows to bands in FamilySquareSlots.lean."""

import argparse
import json
from pathlib import Path

DIRECTORY = Path(__file__).resolve().parent
HEADER = """import Std

namespace LatinExtension.Family

inductive Slot where
  | fixed
  | swap (base shiftZone : Nat) (offset : Int) (high : Bool)
  | band (useZ : Bool) (base shiftZone : Nat) (offset : Int) (i : Fin 4)
  deriving DecidableEq, Repr

def firstSize : Nat → Nat"""


def assigned_rows(record):
    """Map each modified (zone, row) to its Lean slot constructor."""
    rows = {}
    for kind, zone, first, shift_zone, offset in record["bands"]:
        shift = f"({offset})" if offset < 0 else str(offset)
        if kind == "P":
            # A parity swap affects the first and third rows of the band only.
            slots = [(0, f".swap {first} {shift_zone} {shift} false"),
                     (2, f".swap {first} {shift_zone} {shift} true")]
        elif kind in ("X", "Z"):
            use_z = "true" if kind == "Z" else "false"
            slots = [(index, f".band {use_z} {first} {shift_zone} {shift} {index}")
                     for index in range(4)]
        else:
            raise ValueError(f"Unknown band kind {kind!r}")

        for index, slot in slots:
            row = (zone, first + index)
            if row in rows:
                raise ValueError(f"Overlapping bands in zone {zone}, row {first + index}")
            rows[row] = slot
    return rows


def render(records):
    """Return the complete Lean source for a list of four-zone certificates."""
    lines = [HEADER]
    for record in records:
        first_size, second_size = record["sizes"]
        lines.append(f"  | {first_size + second_size} => {first_size}")
    lines.extend(["  | _ => 0", "", "def slot : Nat → Nat → Nat → Slot"])
    for record in records:
        base = sum(record["sizes"])
        for (zone, row), slot in sorted(assigned_rows(record).items()):
            lines.append(f"  | {base}, {zone}, {row} => {slot}")
    lines.extend(["  | _, _, _ => .fixed", "", "end LatinExtension.Family", ""])
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=DIRECTORY / "FamilySquareSlots.lean",
                        help="Lean file to generate or check")
    parser.add_argument("--check", action="store_true",
                        help="compare exact bytes without writing to the output")
    args = parser.parse_args()
    records = json.loads((DIRECTORY / "cores.json").read_text(encoding="utf-8"))
    source = render(records).encode("utf-8")
    if args.check:
        if args.output.read_bytes() != source:
            raise SystemExit(f"{args.output} differs from the rows in cores.json")
        print(f"{args.output.name} matches the rows in cores.json.")
    else:
        args.output.write_bytes(source)


if __name__ == "__main__":
    main()
