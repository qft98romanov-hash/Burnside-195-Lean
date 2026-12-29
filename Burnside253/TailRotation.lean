-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HubClauses

/-! The old splice axiom extends a tenth power by one copy.
This gives all phases in old words. Rotation of the selected list
requires no canonical choice at the new rank. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Burnside253.Step (withRoots)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {a Z : Wd m}

theorem NewFree.rotate (ha : NewFree T a) (hn : 1 ≤ n) (j : ℕ) :
    NewFree T (a.rotate j) := by
  refine ⟨L515.primitive_rotate ha.1 j,S41.cycRed_rotate ha.2.1 j,?_⟩
  intro i hi hit
  obtain ⟨q,eq⟩ := (show List.IsRotated a (a.rotate j) from ⟨j,rfl⟩).symm
  apply ha.2.2 i hi
  by_cases last : i = k+1
  · subst i
    rw [setData_rel_succ] at hit ⊢
    change (List.replicate n (a.rotate j)).flatten ∈ Selection.nextRel T k at hit
    have back := ((Selection.root_iff hn).mp hit).rotate hn le_rfl q
    rw [eq] at back
    exact (Selection.root_iff hn).mpr back
  have shift := (setData T (withRoots T)).ih3_shift i
    (rk_mono (show i ≤ k by omega) le_rfl) _ hit q
  rw [L515.pow_rotate (by simpa using ha.1.length_pos : 0 < (a.rotate j).length),eq] at shift
  exact shift

theorem NewFree.phase_old (ha : NewFree T a) (hn : 1 ≤ n) (old : Z ∈ T.Can k)
    (sub : ten a <:+: Z) (j : ℕ) :
    NewFree T (a.rotate j) ∧ ∃ W ∈ T.Can k, ten (a.rotate j) <:+: W := by
  have fresh : Selection.Fresh T k a := by
    intro i hi
    rw [← setData_rel_of_le T (withRoots T) hi]
    exact ha.2.2 i (by omega)
  obtain ⟨L,R,rfl⟩ := sub
  have longer := T.ih11 k le_rfl a L R L R ha.1 ha.2.1 fresh old old 11 (by decide)
  exact ⟨ha.rotate hn j,_,longer,(rotation_infix a j 10).trans (List.infix_append L _ R)⟩

end Burnside253.Paths.Hub
