import Burnside253.HubLarge
-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HubEquality

/-! Normalize any class using a core word. The core word, its full
list, and its cube are arbitrary. The output does not depend on them. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open Track
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {X Y Z W U V : Wd m}

/-- A class is represented by a word in strip 41 and the local
priority rule is applied exactly once to that word. -/
def Decided (T : TowerFull m n 10 0 (k : ℕ∞)) (X Z : Wd m) : Prop :=
  ∃ U, Core T (withRoots T) U ∧ nextClass T U = nextClass T X ∧ Computed T U Z

end Burnside253.Paths.Hub
