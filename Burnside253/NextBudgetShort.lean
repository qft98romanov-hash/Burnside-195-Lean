-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextBudgetSwitch
import Burnside253.GapReserve

/-! Sharp estimates and disjointness for the short active endpoints.
There is no separate exceptional-site hypothesis in this cube interface. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Bar Span)
open Descending (State)

variable {m n k N M i j t u v : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {p q : ℕ → ℕ} {O Y : Config m}
    {g : Cube T D hn N p O} {f : Cube T D hn M q Y} {x : State}

namespace Cube
variable (g : Cube T D hn N p O)

theorem one_margin (hi : On N i) (l b r : Bool) (off : l = false ∨ r = false) :
    g.w (patch i false b false) i ≤ g.w (patch i l b r) i + 21*p i := by
  have pos := hi.1
  rcases off with rfl | rfl
  · cases r
    · omega
    by_cases on : On N (i+1)
    · have e := g.next (x:=patch i false b false) on (by simp [patch,show i+1 ≠ i-1 by omega])
      rw [updR] at e
      simpa only [w,cost,ite_true] using (e.left i hi (Nat.lt_succ_self _)).loss
    rw [w,g.flatR on]
    exact Nat.le_add_right _ _
  · cases l
    · omega
    by_cases on : On N (i-1)
    · have e := g.next (x:=patch i false b false) on (by simp [patch,show i-1 ≠ i by omega])
      rw [updL hi] at e
      simpa only [w,Span.width_reflect,cost,show i-1+1 = i by omega,ite_true] using
        Front.loss (e.right i hi (by omega))
    rw [w,g.flatL on]
    exact Nat.le_add_right _ _

/-- The effect of a single neighbouring turn and the two letters
saved by the complementary turn give an integer form of (8). -/
theorem endpoint_estimate (hit : i ∈ g.shortActive x)
    (eq : g.w (Function.update x (i-1) false) i = g.w x i ∨
          g.w (Function.update x (i+1) false) i = g.w x i) :
    30*p i + 2 ≤ g.w x i ∧ n*p i + 2 ≤ (O.s i).width + g.w x i + 41*p i ∧
      n*p i + 2 < (O.s i).width + 92*p i := by
  obtain ⟨⟨hi,bit⟩,short⟩ := mem_shortActive.mp hit
  have pos := hi.1
  have loss : g.w (patch i false true false) i ≤ g.w x i + 21*p i := by
    rcases eq with h|h
    · rw [←h,g.reduce hi (Function.update x (i-1) false),Function.update_self,
        Function.update_of_ne (show i ≠ i-1 by omega),bit]
      exact g.one_margin hi _ _ _ (.inl rfl)
    · rw [←h,g.reduce hi (Function.update x (i+1) false),Function.update_self,
        Function.update_of_ne (show i ≠ i+1 by omega),bit]
      exact g.one_margin hi _ _ _ (.inr rfl)
  have sum := ((g.pin_step hi).side.cost g.rules.selected).1
  have v := g.valid zero
  rw [g.start,active_zero] at v
  have upper := v.future g.rules.selected hi (by simp) (g.pin_step hi) (g.valid _).toOrdered
  simp only [debt,Finset.notMem_empty,↓reduceIte,Nat.add_zero] at upper
  unfold w at loss
  unfold w at short ⊢
  omega

/-- Two protected flanks make the reading just as long as the
isolated turn, by the exact four-entry identity in the table. -/
theorem two_protected (hi : On N i) (bit : x i = true)
    (left : g.w (Function.update x (i-1) false) i = g.w x i)
    (right : g.w (Function.update x (i+1) false) i = g.w x i) :
    51*p i ≤ g.w x i := by
  have pos := hi.1
  have h := g.additive hi true
  have lower := g.pin_large hi
  rw [g.reduce hi (Function.update x (i-1) false),Function.update_self,
      Function.update_of_ne (show i ≠ i-1 by omega),
      Function.update_of_ne (show i+1 ≠ i-1 by omega),bit] at left
  rw [g.reduce hi (Function.update x (i+1) false),Function.update_self,
      Function.update_of_ne (show i ≠ i+1 by omega),
      Function.update_of_ne (show i-1 ≠ i+1 by omega),bit] at right
  have original := g.reduce hi x
  rw [bit] at original
  cases e : x (i-1) <;> cases d : x (i+1) <;>
    simp only [e,d] at left right original <;> omega

end Cube
end Burnside253.Paths.Track
