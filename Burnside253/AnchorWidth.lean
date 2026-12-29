-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PairPump

/-! The central cut may be shorter when every current root has a
six-copy splice in the preceding rank. This predicate depends only on
the preceding tower and is common to all words and orientations. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
variable {m n k : ℕ}

def HasShortGate (T : TowerFull m n 10 0 (k : ℕ∞)) : Prop :=
  ∀ {a : Wd m}, Selection.Root T k a →
    Pair.Gate (T.Can k) (List.replicate 6 a).flatten

noncomputable def anchorWidth (T : TowerFull m n 10 0 (k : ℕ∞)) : ℕ := by
  classical
  exact if HasShortGate T then 6 else 10

noncomputable def anchor (T : TowerFull m n 10 0 (k : ℕ∞)) (a : Wd m) :=
  (List.replicate (anchorWidth T) a).flatten

theorem anchorWidth_short {T : TowerFull m n 10 0 (k : ℕ∞)} (h : HasShortGate T) :
    anchorWidth T = 6 := by simp [anchorWidth,h]

theorem anchorWidth_long {T : TowerFull m n 10 0 (k : ℕ∞)} (h : ¬HasShortGate T) :
    anchorWidth T = 10 := by simp [anchorWidth,h]

theorem anchorWidth_cases (T : TowerFull m n 10 0 (k : ℕ∞)) :
    anchorWidth T = 6 ∨ anchorWidth T = 10 := by
  by_cases h : HasShortGate T
  · exact .inl (anchorWidth_short h)
  · exact .inr (anchorWidth_long h)

theorem anchorBounds (T : TowerFull m n 10 0 (k : ℕ∞)) (d : ℕ) :
    6*d ≤ anchorWidth T*d ∧ anchorWidth T*d ≤ 10*d := by
  rcases anchorWidth_cases T with h|h <;> rw [h] <;> omega

theorem gateAnchor {T : TowerFull m n 10 0 (k : ℕ∞)} {a : Wd m} (rt : Selection.Root T k a) :
    Pair.Gate (T.Can k) (anchor T a) := by
  unfold anchor
  by_cases h : HasShortGate T
  · rw [anchorWidth_short h]
    exact h rt
  · rw [anchorWidth_long h]
    exact Pair.gate_of_fresh (T:=T.toTower) T.ih11 le_rfl rt.prim rt.red rt.fresh

end Burnside253.Paths
