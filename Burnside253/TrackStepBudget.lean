-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CornerAdvance

/-! Accounting for one new turn. Each neighbour contributes its budget
exactly once. At the turned place the lower bound follows from its old
upper bound and the cost of a turn. -/

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)

variable {m n k i j N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B : Config m} {p : ℕ → ℕ} {hn : 1 ≤ n} {s : Finset ℕ}

theorem Valid.turn_room (h : Valid T hn N p s A) (hi : On N i) (no : i ∉ s) :
    (A.s i).width + 31*p i ≤ n*p i + 2 := by
  have := h.reserve.turn_room h.toOrdered hi no
  omega

private theorem charge_width (step : Step T D hn N p i A B) (no : i ∉ s)
    (hj : On N j) (ne : j ≠ i) :
    (A.s j).width + debt s j (p j) ≤ (B.s j).width + debt (insert i s) j (p j) ∧
    (B.s j).width + debt s j (p j) ≤ (A.s j).width + debt (insert i s) j (p j) := by
  rw [debt_charge no hj.1]
  rcases lt_or_gt_of_ne ne with l|r
  · have h := step.left j hj l
    have := h.loss
    have := h.gain
    omega
  · have h := step.right j hj r
    have loss := Front.loss h
    have gain := Front.gain h
    simp only [Span.width_reflect] at loss gain
    omega

/-- The numerical invariant is independent of how the new positions
were obtained, once they realize an ordered step. -/
theorem Valid.after_step (h : Valid T hn N p s A) (sel : D.Rel = Selection.nextRel T k)
    (hi : On N i) (no : i ∉ s) (step : Step T D hn N p i A B)
    (ord : Ordered (nextRoots T hn) N p B) :
    Valid T hn N p (insert i s) B := by
  have test := h.future sel hi no step ord
  simp only [Nat.add_zero] at test
  have v : Valid227 T hn N p s A := ⟨h.toOrdered,h.can,h.reserve,Future.toEdge h.future⟩
  refine ⟨ord,step.side.can,?_,?_,?_,?_,Future.after h.future v sel hi no step ord,by simp,
    h.reserve.after sel h.toOrdered ord hi no step (by omega)⟩
  · intro j hj
    by_cases e : j = i
    · subst j
      rw [debt_charge no hi.1]
      omega
    · have low := h.low j hj
      have loss := (charge_width step no hj e).1
      omega
  · intro j hj done
    by_cases e : j = i
    · subst j
      rw [debt_charge no hi.1]
      omega
    have low := h.turned j hj ((Finset.mem_insert.mp done).resolve_left e)
    have loss := (charge_width step no hj e).1
    omega
  · intro j hj fresh
    rw [Finset.mem_insert,not_or] at fresh
    have high := h.high j hj fresh.2
    have gain := (charge_width step no hj fresh.1).2
    omega

  · intro j hj fresh long
    rw [Finset.mem_insert,not_or] at fresh
    have high := h.high_long j hj fresh.2 long
    have gain := (charge_width step no hj fresh.1).2
    omega

theorem valid_empty (lb : 144 ≤ n) (ord : Ordered (nextRoots T hn) N p A)
    (can : A.w ∈ T.Can k)
    (low : ∀ j, On N j → Square.Rich (nextRoots T hn) A.w (p j) (A.s j))
    (seed : SafeSeed (nextRoots T hn) N p A)
    (high : ∀ j, On N j → j ∉ (∅ : Finset ℕ) →
      (A.s j).width+72*p j ≤ n*p j+debt ∅ j (p j)) :
    Valid T hn N p ∅ A := by
  refine ⟨ord,can,(fun j hj => (low j hj).width.trans (Nat.le_add_right _ _)),by simp,?_,fun j hj no _ => high j hj no,?_,?_,
    Reserve.start_band (q:=n-144) (by omega) ord low seed ?_⟩
  · intro i hi no
    have := high i hi no
    omega
  · intro D sel i B hi no step _
    have := high i hi no
    have := (step.side.cost sel).1
    omega
  · intro _ i hi
    left
    simpa [debt] using high i hi (by simp)
  · intro i hi
    have upper := high i hi (by simp)
    simp only [debt,Finset.notMem_empty,ite_false,Nat.add_zero] at upper
    have eq := Nat.mul_le_mul_right (p i) lb
    rw [Nat.add_mul,Nat.sub_mul]
    omega

end Burnside253.Paths.Track
