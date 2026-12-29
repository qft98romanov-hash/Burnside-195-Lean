-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextBudgetCharge
import Burnside253.SharpEdit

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

theorem equal_loss (hi : On N i) (hj : On N j)
    (near : i+1 = j ∨ j+1 = i) (same : p i = p j) (x : State) :
    g.w (Function.update x j false) i + 2 ≤ g.w (Function.update x j true) i + 11*p i ∧
    g.w (Function.update x j true) i + 2 ≤ g.w (Function.update x j false) i + 11*p i := by
  have cap : OverlapCap (nextRoots T hn).family (p i) (p j) (p i-1) := by
    intro z w s u hz hw pz pw ne mt
    have := (overlap hz hw ne mt).2.2 (by omega)
    omega
  have step := ((g.pair hj x).near i hi near).edit g.rules.selected
  have lt := step.exact_cost (g.pin_start.bar _ hi).pos cap
  have := (g.pin_start.bar _ hi).pos
  unfold w
  omega

/-- Both one-sided bounds hold with any fixed value of the central bit. -/
theorem equal_patch (hi : On N i) (hl : On N (i-1)) (hr : On N (i+1))
    (pl : p i = p (i-1)) (pr : p i = p (i+1)) (l b r : Bool) :
    let cost := (if l then 11*p i-2 else 0) + (if r then 11*p i-2 else 0)
    g.w (patch i false b false) i ≤ g.w (patch i l b r) i + cost ∧
      g.w (patch i l b r) i ≤ g.w (patch i false b false) i + cost := by
  have pos := hi.1
  have left := g.equal_loss hi hl (.inr (by omega)) pl (patch i l b false)
  have right := g.equal_loss hi hr (.inl rfl) pr (patch i l b r)
  simp only [updL hi] at left
  simp only [updR] at right
  cases l <;> cases r <;> simp only [Bool.false_eq_true,↓reduceIte] at * <;> omega

end Cube

end Burnside253.Paths.Track
