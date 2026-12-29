-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ClearKeep

/-! A left cut of the literal copy. The two adjacent triangle sides
are recorded by their coordinates in the source and target words. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows

variable {m n k : ℕ}

structure LeftFace (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (O Y : Config m) (z f c π d : ℕ) : Prop where
  old : (O.s z).stop ≤ π
  absorbed : Geometry.Side (nextRoots T one).family O.w (O.s z).stop π
  start : (Y.s z).start ≤ f
  stop : f ≤ (Y.s z).stop
  cut : f ≤ c
  output : Geometry.Side (nextRoots T one).family Y.w f c
  order : c ≤ d
  bound : d ≤ Y.w.length
  oldBound : π+(d-c) ≤ O.w.length
  copy : ∀ j, j < d-c → O.w[π+j]? = Y.w[c+j]?

end Burnside253.Paths.Track
