-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ExtraForce
import Burnside253.RichStable
import Burnside253.GapShield

/-! A newly visible mark must have at least one exposed active neighbour.
A protecting run on each active side makes this impossible. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Bar Span Rich)
open FreeGroup (invRev)
open Descending (State)
open GapShield
variable {m n k N j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)}
    {O : Config m} {M : Span} {X : Wd m}

theorem rich_iff_mark : Rich F X r M ↔ Marked F X r M 47 := by
  constructor <;> rintro ⟨x,c,rfl,h,w⟩ <;> exact ⟨x,c,rfl,h,w⟩

end Burnside253.Paths.Track
