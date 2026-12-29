/- Adapted from LeanChecker.lean (Kim Morrison, Sebastian Ullrich, Apache 2.0).
   Recheck both Burnside namespaces in a single kernel environment. -/
import Lean.CoreM
import Lean.Replay
import Lean.Util.Sorry
open Lean

def ours (m : Name) : Bool :=
  (`BurnsideOdd).isPrefixOf m || (`Burnside253).isPrefixOf m

def targets195 : List Name := [`Burnside253.infinite195, `Burnside253.infinite_all_bases195, `Burnside253.infinite_multiples195, `Burnside253.narrow_195, `Burnside253.reduced_195, `Burnside253.Binary.direct195, `Burnside253.Binary.ball195, `Burnside253.Direct.power75, `Burnside253.Direct.normal195, `Burnside253.Direct.reduced195, `Burnside253.Binary.infinite_binary, `Burnside253.Binary.separation45, `Burnside253.Binary.encode_injective, `Burnside253.Paths.Hub.product_fast, `Burnside253.Paths.Hub.selectedTower195, `Burnside253.Paths.Hub.tower_nf, `Burnside253.Paths.Hub.via_residue, `Burnside253.Paths.WindowTurn.NearPay.step, `Burnside253.Paths.WindowTurn.hush_impossible, `Burnside253.Paths.WindowTurn.no_rich_inside, `Burnside253.Paths.WindowTurn.narrow_rank, `Burnside253.Direct.kernel_union, `Burnside253.Direct.separation75]

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut queue := #[`Burnside253]
  let mut visited : NameSet := {}
  let mut libs : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  while let some m := queue.back? do
    queue := queue.pop
    if visited.contains m then continue
    visited := visited.insert m
    let f ← findOLean m
    let parts ← readModuleDataParts #[f]
    if h : 0 < parts.size then
      let mod := parts[0].1
      for i in mod.imports do
        if ours i.module then queue := queue.push i.module
        else libs := libs.push i
      for n in mod.constNames, ci in mod.constants do
        if let .axiomInfo _ := ci then throw <| IO.userError s!"new axiom {n}"
        if ci.type.hasSorry || (ci.value? true).any (fun e => e.hasSorry) then
          throw <| IO.userError s!"placeholder in {n}"
        decls := decls.insert n ci
    else throw <| IO.userError s!"empty module {m}"
  IO.println s!"Modules: {visited.toList.length}. Entries: {decls.size}."
  let (_, st) ← importModulesCore libs |>.run
  let env ← finalizeImport st libs {} 0 false false (isModule := true)
  if (env.find? `Burnside253.at253).isSome then throw <| IO.userError "contaminated base"
  for n in targets195 do
    if (env.find? n).isSome then throw <| IO.userError s!"unexpected import {n}"
  let fin ← env.toKernelEnv.replay decls
  for n in targets195 do
    if (fin.find? n).isNone then throw <| IO.userError s!"missing {n}"
  IO.println "Kernel replay completed."
