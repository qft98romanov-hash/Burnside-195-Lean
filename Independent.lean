-- SPDX-License-Identifier: GPL-3.0-only
import Lean
import Burnside253

/-! Follow actual transitive dependencies. This also checks that the independent
    proof uses the rank argument but no ready-made infinitude conclusion. -/
open Lean Elab Command
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  for target in [`Burnside253.Binary.direct195, `Burnside253.Binary.ball195,
      `Burnside253.Binary.binary_ball, `Burnside253.Binary.separation45] do
    let mut pending := [target]
    let mut used : NameSet := {}
    repeat
      match pending with
      | [] => break
      | n::ns =>
        pending := ns
        if used.contains n then continue
        used := used.insert n
        let some ci := env.find? n | throwError "missing declaration {n}"
        for m in ci.getUsedConstantsAsSet do
          if !used.contains m then pending := m::pending
    for n in [`Burnside253.Paths.Hub.product_fast, `Burnside253.Paths.Hub.selectedTower195,
              `Burnside253.kernel_union, `Burnside253.Binary.separation45] do
      unless used.contains n do throwError "{target}: missing expected dependency {n}"
    for n in [`Burnside253.infinite195, `Burnside253.at195_of_step, `Burnside253.at195_of_narrow,
              `Burnside253.Paths.Hub.via_residue, `Burnside253.infinite197, `Burnside253.infinite199, `Burnside253.infinite201, `Burnside253.infinite203, `Burnside253.infinite205,
              `Burnside253.infinite207, `Burnside253.infinite_all_bases, `Burnside253.infinite_all_ranks,
              `Burnside253.infinite_odd_fast, `Burnside253.Paths.Hub.via_fork, `Burnside253.Paths.Hub.via_six, `Burnside253.Paths.Hub.via_mix,
              `Burnside253.infinite_of_next, `Burnside253.infinite_of_tower, `BurnsideOdd.Tower.infinite_burnside,
              `sorryAx, `Lean.trustCompiler, `Lean.ofReduceBool, `Lean.ofReduceNat] do
      if used.contains n then throwError "{target}: unwanted dependency {n}"
    IO.println s!"Checked {target} including {used.toList.length} names. No previous infinitude conclusion."
