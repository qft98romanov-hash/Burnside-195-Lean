-- Adapted in December 2026 from the Burnside367 rank-one construction. GPL-3.0-only.
/-
SPDX-License-Identifier: GPL-3.0-only
The relator definition, relSpec_of and relN_eq are adapted from
Mariia Matveeva, BurnsideOdd/RankR.lean, commit
45336ab361e6a1723b88e46ee911ce49f8bb3781.
-/
import Burnside253.First.Stage

namespace Burnside253.Stage
open BurnsideOdd BurnsideOdd.Ind
variable {m n τ k : ℕ}

def relDef (T : TowerFull m n τ 0 ((0 : ℕ) : ℕ∞)) : Set (Wd m) :=
  {w | ∃ x : Wd m, w = (List.replicate n x).flatten ∧ w ∈ T.toTower.Cycl 0 ∧ x.length = 1}

theorem relSpec_of (T : TowerFull m n τ 0 ((0 : ℕ) : ℕ∞)) (D : RankData m)
    (hD : D.Rel = relDef T) : (setData T D).toTower.RelSpecAt (0 + 1) := by
  have hcyc : (setData T D).toTower.Cycl 0 = T.toTower.Cycl 0 :=
    (setData_extends T D).cycl_eq (Nat.lt_succ_self 0)
  refine ⟨fun _ => ?_, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  show (setData T D).Rel (0 + 1) = _
  rw [setData_rel_succ, hD, relDef, hcyc]

end Burnside253.Stage
