-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextBudgetEqual

/-! Equal periods improve the one-sided loss to 11 periods minus two letters. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Bar Span)
open Descending (State)

variable {m n k N M i j t u v : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {p q : ℕ → ℕ} {O Y : Config m}
    {g : Cube T D hn N p O} {f : Cube T D hn M q Y} {x : State}


namespace Cube
variable (g : Cube T D hn N p O)


/-- In a single phase, charge at most one equal-period turn on each
side. A protected side has zero cost. -/
theorem restore_loss (hi : On N i) (near : i+1 = j ∨ j+1 = i)
    (eligible : On N j → x j = true →
      p i = p j ∨ g.w (Function.update x j false) i = g.w x i) :
    g.w (Function.update x j false) i + 2 ≤ g.w x i + 11*p i := by
  have pos := (g.pin_start.bar _ hi).pos
  by_cases act : On N j ∧ x j = true
  · rcases eligible act.1 act.2 with same|eq
    · have loss := (g.equal_loss hi act.1 near same x).1
      rw [←act.2,Function.update_eq_self] at loss
      exact loss
    · omega
  have eq : g.v (Function.update x j false) = g.v x := by
    apply g.agree
    intro t ht
    by_cases h : t = j
    · subst t
      rw [Function.update_self]
      exact (Bool.eq_false_iff.mpr (fun b => act ⟨ht,b⟩)).symm
    rw [Function.update_of_ne h]
  unfold w
  rw [eq]
  omega

theorem restore_identity (hi : On N i) (x : State) :
    g.w (patch i false (x i) false) i + g.w x i =
      g.w (Function.update x (i-1) false) i + g.w (Function.update x (i+1) false) i := by
  have pos := hi.1
  rw [g.reduce hi x,g.reduce hi (Function.update x (i-1) false),
    g.reduce hi (Function.update x (i+1) false)]
  simp only [Function.update_self,Function.update_of_ne (show i ≠ i-1 by omega),
    Function.update_of_ne (show i ≠ i+1 by omega),Function.update_of_ne (show i-1 ≠ i+1 by omega),
    Function.update_of_ne (show i+1 ≠ i-1 by omega)]
  have h := g.additive hi (x i)
  cases l : x (i-1) <;> cases r : x (i+1) <;> omega

/-- Input estimate preceding (15). The second assertion is the
one-sided improvement (15), valid for either protected side. -/
theorem restore_source (hi : On N i) (bit : x i = true)
    (left : On N (i-1) → x (i-1) = true →
      p i = p (i-1) ∨ g.w (Function.update x (i-1) false) i = g.w x i)
    (right : On N (i+1) → x (i+1) = true →
      p i = p (i+1) ∨ g.w (Function.update x (i+1) false) i = g.w x i) :
    (n*p i + 6 ≤ (O.s i).width + g.w x i + 42*p i) ∧
    ((g.w (Function.update x (i-1) false) i = g.w x i ∨
      g.w (Function.update x (i+1) false) i = g.w x i) →
     n*p i + 4 ≤ (O.s i).width + g.w x i + 31*p i) := by
  have pos := hi.1
  have l := g.restore_loss hi (.inr (by omega)) left
  have r := g.restore_loss hi (.inl rfl) right
  have eq := g.restore_identity hi x
  rw [bit] at eq
  have sum : n*p i + 2 ≤ (O.s i).width + g.w (patch i false true false) i + 20*p i :=
    ((g.pin_step hi).side.cost g.rules.selected).1
  omega

end Cube
end Burnside253.Paths.Track
