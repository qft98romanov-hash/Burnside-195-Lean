-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HushReject
import Burnside253.CapRank
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n}

theorem hush_end [Stable T] [Splice6 T] (lb : 195 ≤ n) : NoHush T one := by
  intro L E R U M V D X Z P F G a Q prep left right pre suf ml mr structured win ha word late early room calm
  exact hush_impossible prep lb left right pre suf ml mr structured win ha word late early room calm

#print axioms hush_end
end Burnside253.Paths.WindowTurn
