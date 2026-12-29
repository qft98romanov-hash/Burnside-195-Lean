-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextStrict

/-! The same shift on a maximal block can be read in either direction. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar)
open Burnside253.Step (withRoots)
open Descending (Chain entry live)
variable {m n k N t u i j e r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {L R a : Wd m} {X : Config m} {p : ℕ → ℕ} {A : Chain}
    {g : Cube T (withRoots T) hn N p X} {F : Roots (Fin m × Bool)}

structure StrictShift (X : Config m) (p : ℕ → ℕ) (N l v t u r : ℕ) : Prop
    extends StrictSites X N l v t u where
  pos : 0 < r
  room : t+r ≤ u
  move : ∀ j, t ≤ j → j+r ≤ u → (X.s (j+r)).start = (X.s j).start+v ∧
    (X.s (j+r)).width = (X.s j).width ∧ p (j+r) = p j
  enough : ∀ j, t ≤ j → j ≤ u → (X.s j).stop+v < l+10*v → j+r ≤ u

  early : ∀ j, t ≤ j → j < t+r → (X.s j).start ≤ l+v

end Burnside253.Paths.Track
