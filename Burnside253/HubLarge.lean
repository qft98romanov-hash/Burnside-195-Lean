-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HubWord


/-! A witness in every sufficiently high power class, up to reading
the word backwards with inversions. Each witness respects the unique
short representative whenever it exists. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 LocalGeometry Action
open FreeGroup (invRev)
open Track
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {a : Wd m}

abbrev nextClass (T : TowerFull m n 10 0 (k : ℕ∞)) :=
  (setData T (Step.withRoots T)).toTower.cls (k+1)

end Burnside253.Paths.Hub
