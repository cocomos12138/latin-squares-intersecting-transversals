"""Render the Lean literals from cores.json, or check that the committed literals match."""
import argparse
import json
from pathlib import Path

DIRECTORY = Path(__file__).resolve().parent
PROLOGUE = """import Std

/-! Generated from cores.json by core_data.py. -/
namespace LatinExtension.Core

inductive Kind where | x | z | p deriving Repr, BEq, DecidableEq, Inhabited
structure Band where
  kind : Kind
  zone : Nat
  first : Nat
  shiftZone : Nat
  offset : Int
  deriving Repr, Inhabited
structure Witness where
  q0 : Int
  q1 : Int
  order : List Nat
  deriving Repr, Inhabited
structure Record where
  s0 : Nat
  s1 : Nat
  bands : List Band
  witnesses : List Witness
  deriving Repr, Inhabited
"""


def render(records):
    parts = [PROLOGUE]
    for core in records:
        s0, s1 = core["sizes"]
        bands = []
        for kind, zone, first, shift_zone, offset in core["bands"]:
            bands.append(f"⟨.{kind.lower()}, {zone}, {first}, {shift_zone}, {offset}⟩")
        items = []
        for witness in core["witnesses"]:
            q0, q1 = witness["signs"]
            items.append(f'⟨{q0}, {q1}, {witness["columns"]}⟩')
        parts.extend([f'def case{s0+s1} : Record :=',
                      f'  ⟨{s0}, {s1}, ['+", ".join(bands)+'],',
                      '   ['+',\n    '.join(items)+']⟩', ''])
    parts.append("end LatinExtension.Core\n")
    return '\n'.join(parts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    output = DIRECTORY / "CoreData.lean"
    text = render(json.loads((DIRECTORY / "cores.json").read_text()))
    if args.check:
        if output.read_text() != text:
            raise SystemExit("CoreData.lean differs from cores.json")
        print("CoreData.lean exactly reproduces cores.json.")
    else:
        output.write_text(text)
