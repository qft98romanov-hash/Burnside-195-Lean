-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PriceForce

/-! At the second site of a run with equal periods the clock reads one.
We can therefore compare the two row sums directly. -/
namespace Burnside253.Incoming
open BurnsideOdd Adaptive Descending
variable {A : Chain} {n : ℤ} {i : ℕ}

def FineRow (A : Chain) (i : ℕ) : Prop :=
  ∀ z, (entry A i).F true false z < (entry A i).F false false z + 11*(entry A i).p

/-- A bound on the whole first row, from either a short entry or
a visible following occurrence of the same period. -/
def NarrowCol (A : Chain) (i : ℕ) : Prop :=
  ∀ z, (entry A i).F false false z < 82*(entry A i).p

theorem Valid.narrow_of_short (h : Valid A n) (hi : live A i)
    (small : (entry A i).F false false false < 61*(entry A i).p) :
    NarrowCol A i := by
  intro z
  have col := (h.table i hi true).col false false z false
  simp only [site,↓reduceIte] at col
  omega

theorem Valid.narrow_of_small (h : Valid A n) (hi : live A i)
    (small : (entry A i).F false false false < 64*(entry A i).p)
    (right : (entry A (i+1)).p ≤ (entry A i).p) :
    NarrowCol A i := by
  intro z
  have col := (h.table i hi true).small right false false z false
  simp only [site,↓reduceIte] at col
  omega

theorem Valid.second_low (h : Valid A n) (hi : live A i) (lb : 195 ≤ n)
    (equal : (entry A (i-1)).p = (entry A i).p)
    (small : NarrowCol A i)
    (fine : FineRow A i)
    (s : Bool) : request n (walk A i true) 1 s = (s == false) := by
  let c := atSite A i true
  have cheap : c.a ≤ c.t.p := equal.le
  have tm1 : tm 1 = true := by simpa [tm_zero] using tm_two_mul_add_one 0
  have clock : phase c 1 = true := by rw [phase,ite_eq_left cheap,tm1]
  have ht : c.t.Good n := pay_good h.toGood hi _
  have lower (z : Bool) : c.calc.F false false z < c.calc.F false true z := by
    have col := small z
    change (site A i true).F false false z < 82*(site A i true).p at col
    have raw := fine z
    have band := pay_band A i true false false z
    have band' := pay_band A i true true false z
    dsimp only at band band'
    change (site A i true).F true false z <
      (site A i true).F false false z + 11*(site A i true).p at raw
    have same : c.t = paySite A i true := rfl
    have pe : (site A i true).p = c.t.p := rfl
    rw [←same,pe] at band band'
    rw [pe] at raw col
    have second : c.t.F true false z < 93*c.t.p := by omega
    have bound := mul_le_mul_of_nonneg_right lb (Int.natCast_nonneg c.t.p)
    have sum := (ht.sum false false z).1
    have sum' := (ht.sum true false z).1
    rw [Cell.calc,ite_eq_left cheap]
    simp only [mixed,Bool.not_false,Site.H] at sum sum' ⊢
    omega
  have decide (z : Bool) : c.calc.pass n (phase c 1) s z = (s == false) := by
    have low := lower z
    rw [clock]
    cases s
    · rw [beq_self_eq_true]
      apply (Site.pass_iff _).mpr
      refine ⟨false,?_⟩
      simp only [Site.R,Site.level,↓reduceIte,Bool.not_false]
      omega
    · apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨l,hl⟩ := (Site.pass_iff _).mp yes
      simp only [Site.R,Site.level,↓reduceIte,Bool.not_true,Cell.calc,ite_eq_left cheap,mixed] at hl low
      omega
  rw [walk_eq hi true,request,decide,decide,ite_eq_left rfl]

variable {B : Chain}

theorem Valid.two_equal (h : Valid A n) (hf : Valid B n) (lb : 195 ≤ n)
    (a : live A (i+1)) (b : live B (i+1)) (u : live A (i+2)) (v : live B (i+2))
    (same : atSite A (i+1) true = atSite B (i+1) true)
    (left : (entry A i).p = (entry A (i+1)).p)
    (eq : (entry A (i+2)).p = (entry A (i+1)).p)
    (eq' : (entry B (i+2)).p = (entry B (i+1)).p)
    (small : NarrowCol A (i+2))
    (small' : NarrowCol B (i+2))
    (fine : FineRow A (i+2)) (fine' : FineRow B (i+2))
    (s : Bool) : request n (walk A (i+1) true) 0 s = request n (walk B (i+1) true) 0 s := by
  have clock : tick (atSite A (i+1) true) = 1 := ite_eq_left (And.intro left.le eq.le)
  rw [walk_eq a,walk_eq b,←same,request,request]
  split
  · rfl
  · rw [clock]
    exact (h.second_low u lb eq.symm small fine _).trans (hf.second_low v lb eq'.symm small' fine' _).symm

end Burnside253.Incoming
