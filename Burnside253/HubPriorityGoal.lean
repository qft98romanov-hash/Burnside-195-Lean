-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HubComputed


/-! A fixed new language described directly by the computation on
words. The remaining local conditions no longer quantify over sections. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open Track
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {X Y Z W U V : Wd m}

namespace Decided

/-- The language itself has no choice parameters. -/
def fixedWords (T : TowerFull m n 10 0 (k : ℕ∞)) : Set (Wd m) :=
  {X | Computed T X X}

end Decided
end Burnside253.Paths.Hub
