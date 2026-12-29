-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HubRank


/-! A criterion through IH12 involving a set of words only.
There are no choices of values of can, of paths, or of decompositions
required in advance. The product test itself supplies coverage. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open FreeGroup (invRev)
variable {m n k w d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {S : Set (Wd m)} {A B P U X Y : Wd m}

def carrier (T : TowerFull m n 10 0 (k : ℕ∞)) (S : Set (Wd m)) : RankData m :=
  { Step.withRoots T with Can := S }

end Burnside253.Paths.Hub
