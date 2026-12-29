import Burnside253.ClearCellsRigid
import Burnside253.ClearTerminalPhase
import Burnside253.ClearCellsTerminal
-- SPDX-License-Identifier: GPL-3.0-only

/-! Propagate acceptance of both bits towards the left through the
common entries. The last entry need only agree at right bit zero. -/
namespace Burnside253.Incoming
open Descending Adaptive
open Paths (zero)
variable {A B : Chain} {n : ℤ} {i j t u : ℕ}

def BothAt (A : Chain) (n : ℤ) (u : ℕ) : Prop :=
  ∀ s, request n (walk A u true) 0 s = true

theorem Valid.accept_zero (w : Valid B n) (fixed : ZeroTest B n) (i : ℕ) :
    request n (walk B i true) 0 false = true := by
  by_cases hi : live B i
  · have a := w.accepted hi true
    rw [zero_iff.mpr fixed] at a
    exact a
  have e : walk B i true = [] := by
    unfold walk
    cases room B i true <;> simp [routeCells,hi]
  rw [e,request]

theorem Valid.right_zero (w : Valid B n) (fixed : ZeroTest B n) (i : ℕ) :
    allow B n Paths.zero i true false = true := by
  simp [allow_zero,w.accept_zero fixed]

theorem accept_other (v : Valid A n) (hi : live A i) (hj : live B i)
    (big : (entry B i).p < (entry B (i-1)).p) (same : paySite A i true = paySite B i true) (both : BothAt B n (i+1)) :
    request n (walk B i true) 0 (solve A n i) = true := by
  obtain ⟨l,b,minimal⟩ := v.best hi
  unfold Best at minimal
  have price := minimal.low l minimal.left b minimal.right (!(solve A n i))
  rw [walk_eq hj]
  apply winner_large (c:=atSite B i true) big (l:=l) _ (both b)
  simp only [atSite,site,↓reduceIte,←same]
  exact price

namespace PrefixMatch
variable (h : PrefixMatch A B u)
    (col : ∀ l s, (entry A u).F l s false = (entry B u).F l s false)
    (lin : linearly A) (lin' : linearly B)
include h col lin lin'

theorem left_flat_equiv (le : i ≤ u) :
    flat (site A i false) ↔ flat (site B i false) := by
  rcases le.eq_or_lt with rfl|lt
  · exact h.end_left col lin lin'
  simp only [flat,site,h.read lt]

theorem left_same (le : i ≤ u)
    (head : (entry A (i-1)).p ≤ (entry A i).p ∨ solve A n (i-1) = false) :
    allow A n (solve A n) i false = allow B n zero i false := by
  have prev : next i false < u := by simp [next];have := h.lastA.1;omega
  have sil : silent A i false ↔ silent B i false := by
    have liveEq : live A (next i false) ↔ live B (next i false) := by
      have := h.lastA.2
      have := h.lastB.2
      unfold live;omega
    have nxt : flat (site A (next i false) true) ↔ flat (site B (next i false) true) := by
      simp only [flat,site,h.read prev]
    simp only [silent,liveEq,h.left_flat_equiv col lin lin' le,Bool.not_false,nxt]
  funext b
  rw [allow,allow_zero]
  simp only [sil,←h.period le,←h.period prev.le,h.left prev]
  split
  · rfl
  split
  · next gt => rw [show next i false = i-1 from rfl,head.resolve_left gt.not_ge];cases b <;> rfl
  · rfl

theorem right_both (lt : i < u) (small : (entry A (i+1)).p ≤ (entry A i).p)
    (aa : BothAt A n (i+1)) (bb : BothAt B n (i+1)) :
    allow A n (solve A n) i true = allow B n zero i true := by
  have l : live A (next i true) := h.liveA (Nat.succ_pos i) lt
  have r : live B (next i true) := h.liveB (Nat.succ_pos i) lt
  have sil : silent A i true ↔ silent B i true := by
    have nxt : flat (site A i true) ↔ flat (site B i true) := by
      simp only [flat,site,h.read lt]
    simp only [silent,l,r,Bool.not_true,nxt,h.left_flat_equiv col lin lin' (i:=next i true) lt]
  funext b
  rw [allow,allow_zero]
  simp only [sil,←h.period lt.le,←h.period (i:=i+1) lt,
    show next i true = i+1 from rfl,ite_eq_right small.not_gt,aa b,bb b]

/-- If both choices pass from the right, a winning change further
left with larger period would move the very same property to the left.
At the first place where it stops, both admissible sets agree. -/
theorem previous_off (v : Valid A n) (w : Valid B n) (fixed : ZeroTest B n)
    (lt : i < u) (small : (entry A (i+1)).p ≤ (entry A i).p)
    (aa : BothAt A n (i+1)) (bb : BothAt B n (i+1)) : solve A n i = false := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases pos : 0 < i
    swap
    · exact outside (fun live => pos live.1) _
    have yes := h.liveA pos lt.le
    have yes' := h.liveB pos lt.le
    have e := h.read lt
    by_contra! bad
    have bit : solve A n i = true := Bool.eq_true_of_not_eq_false bad
    have off : solve B n i = false := by rw [zero_iff.mpr fixed];rfl
    have head : (entry A (i-1)).p ≤ (entry A i).p ∨ solve A n (i-1) = false := by
      by_cases big : (entry A i).p < (entry A (i-1)).p
      swap
      · exact .inl (le_of_not_gt big)
      have big' : (entry B i).p < (entry B (i-1)).p := by
        rw [←h.period lt.le,←h.period (i:=i-1) (by omega)]
        exact big
      have a := accept_other v yes yes' big' (h.paidAt lt) bb
      have b := accept_other w yes' yes big (h.paidAt lt).symm aa
      rw [bit] at a
      rw [off] at b
      have l := v.accepted yes true
      have r := w.accepted yes' true
      rw [bit] at l
      rw [off] at r
      right
      apply ih (i-1) (by omega) (by omega)
      · rw [Nat.sub_add_cancel pos];exact big.le
      · rw [Nat.sub_add_cancel pos];intro s;cases s;exact b;exact l
      · rw [Nat.sub_add_cancel pos];intro s;cases s;exact r;exact a
    have ls := h.left_same col lin lin' lt.le head
    have rs := h.right_both col lin lin' lt small aa bb
    apply bad
    rw [solve_eq,←fixed _ yes']
    simp only [step,yes,yes',↓reduceIte,ls,rs,pick,optimal,basis,site,e,h.paidAt lt]

end PrefixMatch
end Burnside253.Incoming

