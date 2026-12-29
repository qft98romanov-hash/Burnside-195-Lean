-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextLeft

/-! A continuing request has a large entry in either row. At a
changed head the other word supplies a sharper witness. The
three-index comparison transports the witness to a zero row. -/
namespace Burnside253.Incoming
open Descending Adaptive
open Paths (zero)
variable {A B C : Chain} {n : ℤ} {i j t u a b r : ℕ}
    {R : ℕ → ℕ → Prop}

/-- The two opposite decisions at a continuing request give large
cells for *both* signs. No hypothesis about the adjacent periods. -/
theorem continued_peak {c : Site} {s v : Bool} (g : c.Good n)
    (run : c.Continues n v s) (i : Bool) :
    ∃ l r, (n-44)*(c.p:ℤ) < 2*c.F l i r := by
  obtain ⟨⟨r,l,yes⟩,b,no⟩ := Site.sides run
  by_cases h : i = s
  · subst i
    have y := no l
    have := (g.sum l s b).1
    refine ⟨l,b,?_⟩
    rw [sub_mul]
    unfold Site.level Site.R at y
    unfold Site.H at y this
    split at y <;> omega
  have eq : i = !s := by cases i <;> cases s <;> simp_all
  have := (g.sum l s r).1
  refine ⟨l,r,?_⟩
  rw [eq,sub_mul]
  unfold Site.level Site.R at yes
  unfold Site.H at yes this
  split at yes <;> omega

theorem from_paid {l r s : Bool} {d : ℤ} (v : Valid A n) (hi : live A i)
    (lim : 21 ≤ d) (high : (n-d)*((entry A i).p:ℤ) < 2*(paySite A i true).F l s r) :
    (n-d)*((entry A i).p:ℤ) < 2*(entry A i).F l s r := by
  by_cases big : 196 ≤ n
  · rw [pay_unchanged v.toGood hi big] at high
    exact high
  rcases pay_band A i true l s r with eq|ex
  · rw [eq] at high;exact high
  have low : 87*((entry A i).p:ℤ) < (entry A i).F l s r := ex.1
  have := mul_le_mul_of_nonneg_right (show n-d ≤ 174 by omega) (Int.natCast_nonneg (entry A i).p)
  omega

theorem best_peak (v : Valid A n) (hi : live A i) :
    ∃ l r, (n-21)*((entry A i).p:ℤ) < 2*(entry A i).F l (!solve A n i) r := by
  obtain ⟨l,r,best⟩ := v.best hi
  have le := best.low l best.left r best.right (!solve A n i)
  have low := ((pay_good v.toGood hi true).sum l (solve A n i) r).1
  refine ⟨l,r,from_paid v hi (by decide) ?_⟩
  change n*((entry A i).p:ℤ) - 20*(entry A i).p < (paySite A i true).F l (solve A n i) r + (paySite A i true).F l (!solve A n i) r at low
  rw [sub_mul]
  omega

end Burnside253.Incoming
