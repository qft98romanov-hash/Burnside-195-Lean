-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CornerSweep
import Mathlib.Data.Finset.Max

/-! At the lower exponent the last old image can fall below the marking
threshold. Instead minimize at the rightmost image that is still marked.
The minimax prefix tolerates this change and every later image stays small. -/
namespace Burnside253.Sweep
open Descending Adaptive
variable {A : Chain} {n : ℤ}

def Boundary (A : Chain) (n : ℤ) (y : State) : Prop :=
  ∀ j, live A j → ¬ bound A n 20 y j → ∃ i, live A i ∧ j < i ∧
    52 * (site A i true).p ≤ len A y i

theorem boundary (g : Descending.Good A n) (hn : 187 ≤ n) (x : State) :
    ∃ y, Width A n 41 y ∧ Boundary A n y := by
  classical
  let z := leftTarget A x
  let S := (Finset.range (A.length+1)).filter fun i =>
    live A i ∧ 52 * (site A i true).p ≤ len A z i
  have mem (i) : i ∈ S ↔ live A i ∧ 52 * (site A i true).p ≤ len A z i := by
    simp only [S,Finset.mem_filter,Finset.mem_range]
    exact ⟨And.right,fun h => ⟨by have := h.1.2;omega,h⟩⟩
  have hiN (i) := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg (site A i true).p)
  have big (i) (hi : live A i) (bad : ¬ bound A n 20 z i) : i ∈ S := by
    apply (mem i).mpr
    unfold bound at bad
    rw [add_mul] at bad
    exact ⟨hi,by have := hiN i;omega⟩
  by_cases ne : S.Nonempty
  swap
  · exact ⟨z,left_core g x,fun j hj bad => (ne ⟨_,big j hj bad⟩).elim⟩
  let i := S.max' ne
  obtain ⟨hi,lg⟩ := (mem i).mp (S.max'_mem ne)
  have high (j) (mj : j ∈ S) : j ≤ i := S.le_max' j mj
  by_cases cheap : bound A n 20 z i
  · refine ⟨z,left_core g x,?_⟩
    intro j hj bad
    exact ⟨i,hi,lt_of_le_of_ne (high j (big j hj bad)) (by rintro rfl;contradiction),lg⟩
  let y := Function.update z i (!(z i))
  have mid : bound A n 20 y i ∧ 52 * (site A i true).p ≤ len A y i := by
    have u := left_core g x i hi
    change bound A n 41 z i at u
    have h := (g.table _ hi true).sum (z (i-1)) (z i) (z (i+1))
    have pos := hi.1
    unfold bound len at cheap u
    rw [add_mul] at cheap u
    simp only [Site.H] at h
    simp only [bound,len,y,Function.update_self,Function.update_of_ne (show i-1 ≠ i by omega),
      Function.update_of_ne (show i+1 ≠ i by omega),add_mul]
    have := hiN i
    omega
  have later (j) (hj : live A j) (lt : i < j) : bound A n 20 y j := by
    have small : len A z j < 52 * (site A j true).p :=
      lt_of_not_ge fun h => (high _ ((mem j).mpr ⟨hj,h⟩)).not_gt lt
    have row := (g.table _ hj true).row (y (j-1)) (z (j-1)) (z j) (z (j+1))
    unfold len at small
    unfold bound len
    rw [show y j = z j by simp [y,lt.ne'],show y (j+1) = z (j+1) by simp [y,show j+1 ≠ i by omega],
      add_mul]
    have := hiN j
    omega
  refine ⟨y,?_,?_⟩
  · intro j hj
    rcases lt_trichotomy j i with lt|rfl|gt
    · unfold bound len
      rw [show y j = leftTarget A x j by simp [y,lt.ne,z],
        show y (j-1) = leftTarget A x (j-1) by simp [y,z,show j-1 ≠ i by omega],left_eq x hj]
      exact (chosen_bound (g.table j hj false) (y (j+1)) _).le
    · exact mid.1.mono (by decide)
    · exact (later j hj gt).mono (by decide)
  · intro j hj bad
    exact ⟨i,hi,lt_of_not_ge (fun h => bad (h.eq_or_lt.elim (by rintro rfl;exact mid.1)
      (later j hj))),mid.2⟩
end Burnside253.Sweep
