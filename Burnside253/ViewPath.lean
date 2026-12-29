import Burnside253.GlueFlat
import Burnside253.HubRecognition
-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TailChartSeven
import Burnside253.IncomingSmall
import Burnside253.ChooseForceCube

/-! Propagation of a first nonzero choice in a common initial list.
A larger neighbour is consulted directly. From the first non-increase
onwards we have an ordinary request whose answer differs. -/
namespace Burnside253.Incoming
open Descending Adaptive
open Paths (zero)
variable {A B C : Chain} {n : ℤ} {i j t u a b r : ℕ}

/-- The choice differs and all dependencies to the left agree. -/
def HeadChange (A : Chain) (n : ℤ) (i : ℕ) : Prop :=
  solve A n i = true ∧ ((entry A (i-1)).p ≤ (entry A i).p ∨ solve A n (i-1) = false)

def TestChange (A B : Chain) (n : ℤ) (i : ℕ) : Prop :=
  ∃ k s, request n (walk A i true) k s ≠ request n (walk B i true) k s

def Seen (A B : Chain) (n : ℤ) (i : ℕ) : Prop :=
  HeadChange A n i ∨ TestChange A B n i

theorem paid_of_flat {d : Bool} (h : flat (site A i d)) : flat (paySite A i d) := by
  intro l s
  by_cases ok : eligible A i
  · rw [pay_as ok,pay_as ok]
    exact (ok d l s false true).2.2 (h l s) (h l (!s))
  rw [pay_plain ok]
  exact h _ _

namespace PrefixMatch
variable (h : PrefixMatch A B u)
include h

theorem paidAt (hi : i < u) : paySite A i true = paySite B i true :=
  congrArg Cell.t (h.cell hi true)

theorem test_more (lo : 0 < i) (hi : i < u) (diff : TestChange A B n i) :
    (∃ k s, (atSite A i true).calc.Continues n (phase (atSite A i true) k) s) ∧
    TestChange A B n (i+1) ∧ ¬silent A i true := by
  obtain ⟨k,s,diff⟩ := diff
  rw [walk_eq (h.liveA lo hi.le),walk_eq (h.liveB lo hi.le),← h.cell hi] at diff
  have cont : (atSite A i true).calc.Continues n (phase (atSite A i true) k) s := by
    intro e
    simp only [request,e,↓reduceIte] at diff
    exact diff rfl
  refine ⟨⟨k,s,cont⟩,?_,?_⟩
  · unfold Site.Continues at cont
    simp only [request,cont,↓reduceIte] at diff
    exact ⟨_,_,diff⟩
  · intro bad
    have flatA := (bad.resolve_left (not_not.mpr (h.liveA (Nat.succ_pos i) hi))).1
    rw [request_flat (c:=atSite A i true) (paid_of_flat flatA),request_flat (c:=atSite A i true) (paid_of_flat flatA)] at diff
    exact diff rfl

theorem head_more (fixed : ZeroTest B n) (lo : 0 < i) (hi : i+1 < u)
    (ch : HeadChange A n i) :
    ¬silent A i true ∧
      (((entry A i).p < (entry A (i+1)).p ∧ HeadChange A n (i+1)) ∨
        TestChange A B n (i+1)) := by
  have left : allow A n (solve A n) i false = allow B n zero i false := by
    have prev : next i false < u := by simp [next];omega
    funext s
    rw [allow_zero,allow]
    simp only [h.quiet hi,h.left prev,← h.read prev,← h.read (by omega : i < u)]
    rw [show next i false = i-1 from rfl]
    split
    · rfl
    split
    · next gt => rw [ch.2.resolve_left gt.not_ge];cases s <;> rfl
    · rfl
  have diff : allow A n (solve A n) i true ≠ allow B n zero i true := by
    intro eq
    have opp : step A n (solve A n) i = step B n zero i := by
      simp only [step,h.liveA lo (by omega),h.liveB lo (by omega),↓reduceIte,left,eq,
        pick,optimal,basis,site,h.paidAt (i:=i) (by omega),h.read (i:=i) (by omega)]
    rw [← solve_eq,ch.1,fixed _ (h.liveB lo (by omega))] at opp
    contradiction
  have cmp (b : Bool) : allow B n zero i true b = if silent A i true then !b
      else if (entry A i).p < (entry A (i+1)).p then !b else
        request n (walk B (i+1) true) 0 b := by
    simp only [allow_zero,← h.quiet hi,← h.read (i:=i) (by omega),← h.read (i:=next i true) hi]
    rfl
  have snd : ¬silent A i true := by
    intro e
    apply diff
    funext b
    rw [cmp,allow,ite_eq_left e,ite_eq_left e]
  refine ⟨snd,?_⟩
  by_cases gt : (entry A i).p < (entry A (i+1)).p
  · left
    refine ⟨gt,?_,.inl (by simpa only [Nat.add_sub_cancel] using gt.le)⟩
    apply Bool.eq_true_of_not_eq_false
    intro no
    apply diff
    funext b
    rw [cmp,allow,ite_eq_right snd,ite_eq_right snd,show next i true = i+1 from rfl,ite_eq_left gt,ite_eq_left gt,no]
    cases b <;> rfl
  · right
    by_contra none
    apply diff
    funext b
    rw [cmp,allow,ite_eq_right snd,ite_eq_right snd,show next i true = i+1 from rfl,ite_eq_right gt,ite_eq_right gt]
    exact not_ne_iff.mp fun ne => none ⟨0,b,ne⟩

theorem seen_next (fixed : ZeroTest B n) (lo : 0 < i) (hi : i+1 < u)
    (ch : Seen A B n i) :
    ¬silent A i true ∧ Seen A B n (i+1) ∧
      ((entry A (i+1)).p ≤ (entry A i).p → TestChange A B n (i+1)) := by
  rcases ch with head|test
  · obtain ⟨snd,(⟨gt,next⟩|test)⟩ := h.head_more fixed lo hi head
    · exact ⟨snd,.inl next,fun le => (gt.not_ge le).elim⟩
    · exact ⟨snd,.inr test,fun _ => test⟩
  obtain ⟨_,more,snd⟩ := h.test_more lo (by omega) test
  exact ⟨snd,.inr more,fun _ => more⟩

theorem seen_all (fixed : ZeroTest B n) (lo : 0 < i) (head : HeadChange A n i)
    (start : i ≤ j) (stop : j < u) : Seen A B n j := by
  induction j,start using Nat.le_induction with
  | base => exact .inl head
  | succ j le ih => exact (h.seen_next fixed (by omega) stop (ih (by omega))).2.1

end PrefixMatch
end Burnside253.Incoming
