-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastWidth
import Burnside253.NextWindowHub

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b U V H M Y G : Wd m} {I : Span}

abbrev oldClass (T : TowerFull m n 10 0 (k : ℕ∞)) :=
  (setData T (withRoots T)).toTower.cls k

end Burnside253.Paths.WindowTurn
