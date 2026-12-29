module

import Lean
import all Lake.Check.Axioms

/-!
Inspect logical dependencies even for auxiliary results outside the final
theorems' import closure. Only run this on a trusted local build. The two
kernel replays of the serialized main theorems use scripts/compare.sh.
-/

open Lean

private def inspect (mods : Array Name) : IO Unit := do
  let imports : Array Import := mods.map fun mod => { module := mod }
  let (_, state) ← (importModulesCore imports).run
  let env ← finalizeImport state imports {} (leakEnv := false) (loadExts := false)
  let mut seen := #[]
  let mut names := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod == `Challenge then throw (IO.userError "Problem imported into the proof")
    if mod == `Solution || (`Plaquette).isPrefixOf mod then
      unless data.isModule do throw (IO.userError s!"Missing module header in {mod}")
      seen := seen.push mod
      names := names ++ data.constNames
  unless seen.qsort Name.quickLt == mods.qsort Name.quickLt do
    throw (IO.userError "Module inventory mismatch")
  let source : LeanExport.ExportedEnv := { constMap := env.constants.map₁, constOrder := #[] }
  let mut proofs := 0
  let mut definitions := 0
  let mut logical := #[]
  let mut implementations := #[]
  for n in names do
    let some ci := source.constMap[n]? | throw (IO.userError s!"Missing declaration {n}")
    match ci with
    | .thmInfo _ => proofs := proofs + 1
    | .defnInfo _ => definitions := definitions + 1
    | .axiomInfo _ | .quotInfo _ => throw (IO.userError s!"Unexpected primitive {n}")
    | _ => pure ()
    if ci.isPartial || ci.isUnsafe then
      implementations := implementations.push n
    else
      logical := logical.push n
  unless proofs > 0 && definitions > 0 do throw (IO.userError "Empty solution")
  let ctx : Lake.Check.Axioms.Context :=
    { solution := source, legalAxioms := Std.HashSet.ofArray #[`propext, `Classical.choice, `Quot.sound] }
  let (_, s) ← IO.ofExcept <|
    (Lake.Check.Axioms.loop.run ctx).run { worklist := logical, checked := {} }
  for n in s.checked do
    let some ci := source.constMap[n]? | throw (IO.userError s!"Missing dependency {n}")
    if ci.isPartial || ci.isUnsafe then
      throw (IO.userError s!"Executable implementation in logical closure of {n}")
  -- Include compiler-generated implementations only in the second traversal.
  IO.ofExcept <| (Lake.Check.Axioms.loop.run ctx).run' { s with worklist := implementations }
  IO.println s!"Solution modules {seen.size}"
  IO.println s!"Declarations {names.size}, theorems {proofs}, definitions {definitions}"
  IO.println s!"Implementation details {implementations.size}, none in logical closure"
  IO.println "Permitted axioms propext Classical.choice Quot.sound"

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [inventory] := args | throw (IO.userError "Expected solution module inventory")
  let mods := (← IO.FS.lines inventory).map String.toName
  withImporting (inspect mods)
