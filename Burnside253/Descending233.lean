-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Descending

/-! The first integer boundary of the short-cell propagation argument.
These are costs of an abstract chain, not a realization in a free word. -/
namespace Burnside253.Descending
open Adaptive

/-- Integer savings of one letter at each of two edges and in the
original short cell. At n=233 this suffices for every period p≤6. -/
theorem Good.forced53 {A : Chain} {i : ℕ} {n : ℤ} {l s b : Bool}
    (h : Good A n) (hi : live A i)
    (hn : 234*(site A i true).p ≤ (site A i true).H n + 6)
    (short : (site A i true).F l s b < 53*(site A i true).p) :
    solve A n i = s ∧ ∀ d j z, ask n (ray A i d) j z = (z == s) := by
  apply h.forced hi
  intro a c
  have := (h.table i hi true).row a l s c
  have := (h.table i hi true).col l s c b
  omega

/-- When the errors at the two endpoints are separately integral
and strictly smaller than 10p, the lower sum saves two letters. -/
theorem force53_two_ends {t : Site} {n : ℤ} {l s b : Bool} (h : t.Good n)
    (hn : 234*t.p ≤ t.H n + 7)
    (ends : ∀ a c, t.H n - 20*t.p + 2 ≤ t.F a s c + t.F a (!s) c)
    (short : t.F l s b < 53*t.p)
    (j : ℕ) (z : Bool) (tail : List Site) :
    ask n (t::tail) j z = (z == s) := by
  have low (a c : Bool) : t.R n a s c < t.H n - 24*t.p := by
    have := h.row a l s c
    have := h.col l s c b
    have := ends a c
    unfold Site.R
    omega
  have ok (v c : Bool) : t.pass n v z c = (z == s) := by
    by_cases e : z = s
    · subst z
      rw [beq_self_eq_true]
      apply (Site.pass_iff _).mpr
      refine ⟨false,?_⟩
      have := low false c
      unfold Site.level; split <;> omega
    · have eq : z = !s := by cases z <;> cases s <;> simp_all
      have no : (z == s) = false := by simp [e]
      rw [no,eq]
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨a,ha⟩ := (Site.pass_iff _).mp yes
      have := low a c
      have := Site.complement t n a s c
      unfold Site.level at ha; split at ha <;> omega
  rw [ask,ok,ok]; simp

namespace Example233
def edge : Entry := ⟨82,fun _ _ _ => 9553, fun _ _ => false,fun _ _ _ => false,false⟩

def cost0 (l b : Bool) : ℤ :=
  757 - (if l then 167 else 0) - (if b then 167 else 0)

def center : Entry :=
  ⟨8,fun l s b => if s then 1706-cost0 l b else cost0 l b,fun _ _ => false,fun _ _ _ => false,false⟩

def sample : Chain := [edge,center,edge]

private theorem edge_good (q : ℕ) : (Site.mk 82 q edge.F).Good 233 := by
  constructor
  · exact (by decide : 0 < 82)
  · intro l s b
    change (233:ℤ)*82-20*82 < 9553+9553 ∧ (9553:ℤ)+9553 < 233*82+20*82
    decide
  · exact fun _ _ _ _ => (by decide : (9553:ℤ) < 9553+21*82)
  · exact fun _ _ _ _ => (by decide : (9553:ℤ) < 9553+21*82)
  · intro _ l s b c; exact (by decide : (9553:ℤ) < 9553+12*82)

private theorem center_good : (site sample 2 true).Good 233 := by
  constructor
  · decide
  · intro l s b; cases l <;> cases s <;> cases b <;> decide
  · intro l l' s b; cases l <;> cases l' <;> cases s <;> cases b <;> decide
  · intro l s b c; cases l <;> cases s <;> cases b <;> cases c <;> decide
  · intro h; exact absurd h (by decide)

theorem good : Good sample 233 := by
  constructor
  · intro i hi d
    have hh : 1 ≤ i ∧ i ≤ 3 := hi
    have cases3 : i=1 ∨ i=2 ∨ i=3 := by omega
    rcases cases3 with rfl|rfl|rfl
    · cases d
      · exact edge_good _
      · exact edge_good _
    · cases d
      · have eq : site sample 2 false = site sample 2 true := by
          unfold site
          congr 1
          funext l s b
          cases l <;> cases s <;> cases b <;> decide
        rw [eq]; exact center_good
      · exact center_good
    · cases d <;> exact edge_good _
  · intro i hi d no
    have hh : 1 ≤ i ∧ i ≤ 3 := hi
    have cases3 : i=1 ∨ i=2 ∨ i=3 := by omega
    rcases cases3 with rfl|rfl|rfl
    · cases d <;> exact fun _ _ => rfl
    · cases d <;> exact absurd (by decide) no
    · cases d <;> exact fun _ _ => rfl

  · intro i hi
    have hh : 1 ≤ i ∧ i ≤ 3 := hi
    have cases3 : i=1 ∨ i=2 ∨ i=3 := by omega
    rcases cases3 with rfl|rfl|rfl <;> decide

theorem endpoints (l s b : Bool) :
    (site sample 2 true).H 233 - 20*(site sample 2 true).p + 2 =
    (site sample 2 true).F l s b + (site sample 2 true).F l (!s) b := by
  cases l <;> cases s <;> cases b <;> decide

theorem boundary :
    (site sample 2 true).F true false true = 423 ∧
    423 < 53*(site sample 2 true).p ∧
    (site sample 2 true).G 233 true false = 2056 ∧
    (site sample 2 true).level 233 false = 2056 ∧
    ask 233 (ray sample 2 true) 0 true = true := by
  constructor
  · decide
  constructor
  · decide
  constructor
  · decide
  constructor
  · decide
  change ask 233 [site sample 2 true,site sample 3 true] 0 true = true
  rw [ask,BurnsideOdd.tm_zero]
  have p : (site sample 2 true).pass 233 false true false = true := by decide
  have q : (site sample 2 true).pass 233 false true true = false := by decide
  have t : (site sample 2 true).tick = 0 := by decide
  simp only [p,q,t, Bool.true_eq_false,↓reduceIte,Nat.add_zero]
  rw [ask,BurnsideOdd.tm_zero]; decide

end Example233
end Burnside253.Descending

