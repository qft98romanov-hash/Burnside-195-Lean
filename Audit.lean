-- SPDX-License-Identifier: GPL-3.0-only
import Lean
import Burnside253

/- Check all constants in the imported project modules and the union
   of their dependencies. This includes private and generated names. -/
open Lean Elab Command
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let mut pending := []
  let mut mods : NameSet := {}
  let mut thms := 0
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.allImportedModuleNames[idx.toNat]!
    unless (`Burnside253).isPrefixOf m || (`BurnsideOdd).isPrefixOf m do continue
    mods := mods.insert m
    pending := n::pending
    if let .thmInfo _ := ci then thms := thms + 1
    if let .axiomInfo _ := ci then throwError "local axiom {n}"
  if pending.isEmpty then throwError "no project declarations"
  IO.println s!"Project declarations {pending.length}, theorem declarations {thms}, nonempty modules {mods.toList.length}"
  let mut used : NameSet := {}
  let mut axioms : NameSet := {}
  repeat
    match pending with
    | [] => break
    | n::ns =>
      pending := ns
      if used.contains n then continue
      used := used.insert n
      let some ci := env.find? n | throwError "missing declaration {n}"
      if let .axiomInfo _ := ci then
        axioms := axioms.insert n
        unless [`propext, `Classical.choice, `Quot.sound].contains n do
          throwError "unexpected axiom {n}"
      for m in ci.getUsedConstantsAsSet do
        if !used.contains m then pending := m::pending
  IO.println s!"Transitive closure {used.toList.length}"
  for n in axioms.toList do IO.println s!"Axiom {n}"
  IO.println "Audit complete."
