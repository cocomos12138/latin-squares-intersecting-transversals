import Lake
open Lake DSL

package LatinSquare30 where
  version := v!"0.1.0"

lean_lib LatinCert
lean_lib X28
lean_lib N30

/-- Generate the finite certificate inputs, rebuild the complete proof in a
    fresh directory and install its audited modules in Lake's library path. -/
@[default_target]
target GhafariWanless pkg : Unit := do
  let lean ← getLean
  Job.async do
    proc {cmd := "python3", args := #["-B", "general/verify_end_to_end.py",
      "--lean", lean.toString, "--export-oleans", pkg.leanLibDir.toString], cwd := pkg.dir}
