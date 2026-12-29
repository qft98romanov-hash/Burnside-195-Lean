-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TailChartTurn
import Burnside253.Gap231Flat

/-! Seven copies in common with a fixed chart prevent any winning
turn on their left, even after all larger periods have been decided. -/
namespace Burnside253.Incoming
open Descending
open Paths (zero)
variable {A : Chain} {n : ℤ} {i j : ℕ}

theorem segment_zero (hj : live A j)
    (test : ∀ t, 0 < t → t ≤ j → step A n zero t = false)
    (last : silent A j true ∨ (entry A (j+1)).p ≤ (entry A j).p)
    (lo : 0 < i) (hi : i ≤ j) : solve A n i = false := by
  refine descending (A:=A) (P:=fun t => t ≤ j → solve A n t = false) ?_ i
    ⟨lo,hi.trans hj.2⟩ hi
  intro t ht ih le
  have agree (d : Bool) : allow A n (solve A n) t d = allow A n zero t d := by
    funext b
    unfold allow
    split
    · rfl
    next sound =>
      split
      next larger =>
        have on : live A (next t d) := by
          by_contra h
          exact sound (.inl h)
        have within : next t d ≤ j := by
          cases d
          · simp [next];omega
          rcases le.lt_or_eq with lt|rfl
          · exact lt
          exact ((last.resolve_left sound).not_gt larger).elim
        rw [ih _ on larger within]
        rfl
      · rfl
  rw [solve_eq,← test t ht.1 le]
  unfold step
  rw [agree,agree]

theorem drop_between {a b : ℕ} {p : ℕ → ℕ} (lt : a < b) (same : p b = p a) :
    ∃ j, a ≤ j ∧ j < b ∧ p (j+1) ≤ p j := by
  by_contra! up
  have grow (j : ℕ) (lo : a < j) (hi : j ≤ b) : p a < p j := by
    induction j,lo using Nat.le_induction with
    | base => exact up a le_rfl lt
    | succ j lo ih => exact (ih (by omega)).trans (up j (by omega) hi)
  exact (grow b lt le_rfl).ne same.symm

end Burnside253.Incoming

