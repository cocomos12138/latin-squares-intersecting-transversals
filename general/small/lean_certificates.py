"""Expand the published finite certificates into Lean kernel proof inputs."""
import argparse
import json
from pathlib import Path

from small import DATA, instance
from lean_instance import extrema


def pack(values):
    return hex(int.from_bytes(bytes(values), "little"))


def inverse(values):
    result = [0] * len(values)
    for i, value in enumerate(values):
        result[value] = i
    return result


def flatten(rows):
    return (value for row in rows for value in row)


def module(record):
    n = record["n"]
    data = instance(record)
    table, witnesses = data["square"], data["transversals"]
    sign, lower, upper, second, top, target = extrema(table)
    if sign != 1:
        raise ValueError(f"order {n} requires another displacement orientation")
    symbols = ([table[r][c] for r, c in enumerate(w)] for w in witnesses)
    alternate = (next(i for i, w in enumerate(witnesses) if w[r] != witnesses[0][r])
                 for r in range(n))
    fields = {
        "table": flatten(table),
        "rowInv": flatten(map(inverse, table)),
        "colInv": flatten(map(inverse, zip(*table))),
        "choices": flatten(witnesses),
        "witnessColInv": flatten(map(inverse, witnesses)),
        "witnessSymInv": flatten(map(inverse, symbols)),
        "alternate": alternate,
        "lower": (v+128 for v in lower),
        "upper": (v+128 for v in upper),
        "second": (v+128 for v in second),
        "topCol": top,
    }
    literal = "\n".join(f"  {key} := {pack(values)}" for key, values in fields.items())
    return f"""import SmallReflection

namespace LatinExtension.Small.Order{n}
open LatinCert

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def d : Data where
  n := {n}
  nw := {len(witnesses)}
{literal}

theorem exists_square : ∃ s : Square {n}, IsLatin s ∧ PairwiseIntersect s ∧ NoPinned s := by
  refine ⟨d.square, latin (by decide), intersect (by decide) ({target}) (by decide) ?_ (by decide),
    noPinned (by decide) (by decide) (by decide) (by decide)⟩
  intro k
  change ({sum(lower)} : Int) ≤ -{n*(n-1)//2} - {n}*k → {target} ≤ -{n*(n-1)//2} - {n}*k
  omega

end LatinExtension.Small.Order{n}
"""


def generate(destination):
    records = json.loads(DATA.read_text())
    if [r["n"] for r in records] != list(range(32, 101, 2)):
        raise ValueError("the finite certificates must cover the even orders 32 through 100")
    for record in records:
        (destination / f'SmallOrder{record["n"]}.lean').write_text(module(record), encoding="utf-8")
    names = [f'SmallOrder{r["n"]}' for r in records]
    imports = "\n".join("import " + n for n in ["X28", "N30", *names])
    cases = ["  | ⟨0, _⟩ => X28.exists_square", "  | ⟨1, _⟩ => N30.exists_square"]
    cases.extend(f"  | ⟨{(n-28)//2}, _⟩ => Order{n}.exists_square" for n in range(32, 101, 2))
    branches = "\n".join(cases)
    (destination / "SmallOrders.lean").write_text(f"""{imports}

namespace LatinExtension.Small
open LatinCert

private theorem atIndex (i : Fin 37) :
    ∃ s : Square (28 + 2*i.val), IsLatin s ∧ PairwiseIntersect s ∧ NoPinned s :=
  match i with
{branches}
  | ⟨k+37, h⟩ => by omega

theorem evenThrough100 (n : Nat) (lower : 28 ≤ n) (upper : n ≤ 100) (even : n%2 = 0) :
    ∃ s : Square n, IsLatin s ∧ PairwiseIntersect s ∧ NoPinned s := by
  have h := atIndex ⟨(n-28)/2, by omega⟩
  have eq : 28+2*((n-28)/2) = n := by omega
  exact eq ▸ h

end LatinExtension.Small
""", encoding="utf-8")
    return names


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    generate(parser.parse_args().destination)
