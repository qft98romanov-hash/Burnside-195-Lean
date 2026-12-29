-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Lower227

/-! # Direct two-stage normalization on strip 83

The first run on a corner cube may use any ties and in particular the
constant false function. Its output is in strip 44, so the second run
uses ordinary geometric priorities. Neither run needs a core input. -/

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Burnside253.Step (withRoots)
open Track
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {X Y Z W : Wd m}

namespace Decided
variable (hn : 195 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k)

include hn ho hs hk

theorem class227 [Burnside253.Paths.Hub.Stable T] (e : nextClass T X = nextClass T Y) :
    rule227 hn T X = rule227 hn T Y :=
  (spec227 hn T X).equal227 (spec227 hn T Y) hn ho hs hk e

end Decided
end Burnside253.Paths.Hub
