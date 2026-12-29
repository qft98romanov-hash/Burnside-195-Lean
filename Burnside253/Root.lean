-- SPDX-License-Identifier: GPL-3.0-only
-- December 2026. The selected root list suffices for the energy bound.
import Burnside253.Selection
import Burnside253.Line

namespace Burnside253
open BurnsideOdd BurnsideOdd.S72 Packing

variable {m n i : ℕ} {R R' : ℕ∞} {T : TowerFull m n 10 0 R}

/-- The current-rank overlap needed for the line lemma follows directly
from the root list, independently of the new canonical map. -/
theorem RootOverlap.ofSelection (U : Tower m n 10 0 R')
    (hn : 1 ≤ n) (hnew : U.Rel (i+1) = Selection.nextRel T i) :
    RootOverlap U i := by
  intro x y c hx hy px py hne hle
  change (List.replicate n x).flatten ∈ U.Rel (i+1) at hx
  change (List.replicate n y).flatten ∈ U.Rel (i+1) at hy
  rw [hnew, Selection.root_iff hn] at hx hy
  have h := (Selection.same_overlap hx hy hne hle px py).1
  exact Nat.lt_of_lt_of_le h (Nat.min_le_left _ _)

/-- The actual estimate for a selected root, with IH 3 and the required
piece of IH 5 discharged by the selection rule. -/
theorem line_bound_selected (U : Tower m n 10 0 R') (hn : 110 ≤ n)
    (hi : (i : ℕ∞) ≤ R) (hi' : (i : ℕ∞) ≤ R')
    (hold : ∀ j, j ≤ i → U.Rel j = T.Rel j)
    (hnew : U.Rel (i+1) = Selection.nextRel T i)
    (h7 : U.H7) (h12 : U.H12 0)
    (h9 : ∀ A u, A ∈ U.Can i → u <:+: A → u ≠ [] → FreeGroup.mk u ∉ U.N i)
    {b A : Wd m} {k : ℕ} (hb : b ∈ Rt U (i+1)) (hk : 31 ≤ k)
    (hA : A ∈ U.Can i) (hin : (List.replicate k b).flatten <:+: A) :
    score (Rt U (i+1)) (U.can i (List.replicate k b).flatten) ≤ k-20 :=
  line_bound U hn h7 h12 hi' (Selection.next_ih3 U (by omega) hi hold hnew)
    h9 (RootOverlap.ofSelection U (by omega) hnew) hb hk hA hin

end Burnside253
