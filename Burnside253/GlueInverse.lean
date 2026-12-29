-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HubRecognition
import Burnside253.HubClauses


/-! Reversing the common power, both outside words and the complete
charts used to recognize a fixed word. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain)

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {X a : Wd m} {A : Chain}

theorem NewFree.rev (ha : NewFree T a) (hn : 1 ≤ n) : NewFree T (invRev a) := by
  refine ⟨S41.primitive_invRev ha.1,S41.cycRed_invRev ha.2.1,?_⟩
  intro j hj bad
  have back : invRev (List.replicate n (invRev a)).flatten ∈ (setData T (withRoots T)).Rel j := by
    by_cases eq : j = k+1
    · subst j
      exact (selected_ih3 T (withRoots T) hn rfl).2.2.1 _ bad
    exact (setData T (withRoots T)).ih3_inv j (rk_mono (show j ≤ k by omega) le_rfl) _ bad
  rw [S41.invRev_pow,FreeGroup.invRev_invRev] at back
  exact ha.2.2 j hj back

theorem rev_join (a L R : Wd m) (d : ℕ) :
    invRev (joinAt a d L R) = joinAt (invRev a) d (invRev R) (invRev L) := by
  simp only [joinAt,FreeGroup.invRev_append,S41.invRev_pow,List.append_assoc]

end Burnside253.Paths.Hub
