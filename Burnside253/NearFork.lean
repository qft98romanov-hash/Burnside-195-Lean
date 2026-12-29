-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastCost

/-! The actual first product and its return through the opposite periodic line. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k : ℕ}

def RecoverArm (T : TowerFull m n 10 0 (k : ℕ∞)) (A D W b : Wd m) : Prop :=
  ∃ K J U, D++W++invRev K ∈ T.Can k ∧ K++invRev W++(J++U)∈T.Can k ∧
    FracPower b (invRev J++W) ∧ 12*b.length ≤ J.length ∧
    T.can k ((D++W++invRev K)++(K++invRev W++(J++U)))=A

end Burnside253.Paths.WindowTurn
