-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PinGap

/-! # Unmatched labels seen only across edges with a nonconstant table

A silent edge already stops a request in the preceding table. Its
successor needs no restriction on requests from that direction. -/

namespace Burnside253.Incoming
open Adaptive Descending
variable {A : Chain} {n : ℤ} {i : ℕ} {d : Bool} {R : ℕ → ℕ → Prop}

def WeakPinned (A : Chain) (n : ℤ) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ i, live A i → (∀ j, ¬R i j) → solve A n i = false ∧
    ∀ d, ¬silent A i (!d) → ∀ k b, request n (walk A i d) k b = !b

theorem not_silent_back (hi : live A i) (edge : ¬silent A i d) :
    ¬silent A (next i d) (!d) := by
  have pos := hi.1
  have back : next (next i d) (!d) = i := by
    cases d <;> simp [next]
    omega
  unfold silent
  rw [back,Bool.not_not]
  rintro (no|⟨out,inc⟩)
  · exact no hi
  · exact edge (.inr ⟨inc,out⟩)

namespace Valid

theorem quiet_solve (h : Valid A n) (hn : 229 ≤ n) (hi : live A i)
    (l : silent A i false) (r : silent A i true)
    (small : (entry A i).F false false false ≤ 94*(entry A i).p) :
    solve A n i = false := by
  obtain ⟨a,b,best⟩ := h.best hi
  unfold Best at best
  have ha := best.left
  have hb := best.right
  simp [allow,l] at ha
  simp [allow,r] at hb
  subst a b
  have bound := best.low false best.left false best.right false
  rw [pay_unchanged h.toGood hi (by omega)] at bound
  have ht := h.table i hi true
  have sum := (ht.sum false false false).1
  have hn' := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg (entry A i).p)
  apply Bool.eq_false_iff.mpr
  intro yes
  simp only [site,yes,Site.H,Bool.not_false,↓reduceIte] at bound sum
  omega

theorem weak_pin_pass (h : Valid A n) (hn : 229 ≤ n)
    (pass : ∀ i, live A i → (∀ j, ¬R i j) → ∀ d, ¬silent A i (!d) →
      ∀ k b r, ((∀ j, ¬R (next i d) j) → r = false) →
      (atSite A i d).calc.pass n (phase (atSite A i d) k) b r = !b)
    (low : ∀ i, live A i → (∀ j, ¬R i j) → silent A i false → silent A i true →
      (entry A i).F false false false ≤ 94*(entry A i).p) :
    WeakPinned A n R := by
  have along (d : Bool) (i : ℕ) (hi : live A i) (e : ∀ j, ¬R i j)
      (inc : ¬silent A i (!d)) (k : ℕ) (b : Bool) :
      request n (walk A i d) k b = !b := by
    induction i using WellFounded.induction (measure (fun i => room A i d)).wf generalizing k b with
    | h i ih =>
      rw [walk_eq hi d,request]
      have z := pass i hi e d inc k b false (fun _ => rfl)
      by_cases quiet : silent A i d
      · have eq : (atSite A i d).calc.pass n (phase (atSite A i d) k) b false =
            (atSite A i d).calc.pass n (phase (atSite A i d) k) b true := by
          exact calc_flat (fun l z => pay_quiet h.toGood hi quiet l z false true) _ _
        rw [ite_eq_left eq,z]
      by_cases prev : ∀ j, ¬R (next i d) j
      · have liveN : live A (next i d) := by
          by_contra off
          exact quiet (.inl off)
        have lt : room A (next i d) d < room A i d := by
          unfold live at hi
          cases d <;> simp [room,next] <;> omega
        have tail := ih _ lt liveN prev (not_silent_back hi quiet)
        rw [z]
        split
        · rfl
        · next ne =>
          rw [tail]
          cases b <;> cases v : (atSite A i d).calc.pass n (phase (atSite A i d) k) _ true <;>
            simp_all
      · have o := pass i hi e d inc k b true (fun a => (prev a).elim)
        rw [z,o,ite_eq_left rfl]
  intro i hi e
  refine ⟨?_,fun d => along d i hi e⟩
  have fromSide (d : Bool) (inc : ¬silent A i (!d)) : solve A n i = false := by
    have yes := h.accepted hi d
    rw [along d i hi e inc] at yes
    simpa using yes
  by_cases left : silent A i false
  · by_cases right : silent A i true
    · exact h.quiet_solve hn hi left right (low i hi e left right)
    · exact fromSide false right
  · exact fromSide true left

end Valid
end Burnside253.Incoming
