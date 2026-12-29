-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.MarkTables

/-! The 11-period alignment test. All lengths here are numbers of
letters. The two one-letter savings come from the strict 10-period
bounds on the old triangles. -/
namespace Burnside253.Room
open Adaptive
variable {t : Site} {n : ℤ}

def Fits (t : Site) (n : ℤ) : Prop :=
  ∀ l r, t.F l false r + 31*t.p ≤ n*t.p + 2

/-- The initial upper bound and two changes of strictly less than
21 periods each suffice universally from 230 on. -/
theorem enough (g : t.Good n) (cap : 2*t.F false false false ≤ (n+84)*t.p)
    (gap : 230*t.p ≤ n*t.p + 9) : Fits t n := by
  intro l r
  have a := g.row l false false r
  have b := g.col false false r false
  rw [add_mul] at cap
  omega

theorem all (g : t.Good n) (cap : 2*t.F false false false ≤ (n+84)*t.p)
    (hn : 230 ≤ n) : Fits t n := by
  apply enough g cap
  have := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg t.p)
  omega

theorem nine (g : t.Good 229) (cap : 2*t.F false false false ≤ (229+84:ℤ)*t.p)
    (hp : t.p ≤ 9) : Fits t 229 :=
  enough g cap (by omega)

theorem small_neighbor (g : t.Good 229) (cap : 2*t.F false false false ≤ (229+84:ℤ)*t.p)
    (hp : t.q ≤ t.p) : Fits t 229 := by
  intro l r
  have a := g.row l false false r
  have b := g.small hp false false r false
  omega

/-- Exact additive integer countertable with p=10. Each contribution
to the local sum deficit is 99 letters. Both neighbours can have
period greater than 10. No claim of word realization. -/
def counter : Site :=
  ⟨10,11,fun l s b =>
    let x : ℤ := 1565 + (if l then 209 else 0) + (if b then 209 else 0)
    if s then 2092-x else x⟩

theorem regular : counter.Good 229 := by
  constructor
  · decide
  · intro l s b; cases l <;> cases s <;> cases b <;> decide
  · intro l l' s b; cases l <;> cases l' <;> cases s <;> cases b <;> decide
  · intro l s b b'; cases l <;> cases s <;> cases b <;> cases b' <;> decide
  · intro h; exact (by decide : ¬counter.q ≤ counter.p) h |>.elim

theorem obstruction :
    2*counter.F false false false = (229+84:ℤ)*counter.p ∧
    counter.F true false true = 1983 ∧ counter.F true true true = 109 ∧
    counter.F true true true < 11*counter.p ∧ ¬Fits counter 229 := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  intro h
  exact (by decide : ¬ counter.F true false true + 31*counter.p ≤ (229:ℤ)*counter.p + 2)
    (h true true)

end Burnside253.Room
