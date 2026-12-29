-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideFace

/-! Right boundary of a positive copy. The side is given directly
in the coordinates of the left face on the reflected word. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Span Bar)
variable {m n k : ℕ}

def Far (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n) (A : Wd m) (r : ℕ) : Prop :=
  ∃ I p, Bar (nextRoots T one) A p I ∧ r ≤ I.start ∧
    Geometry.Side (nextRoots T one).family (invRev A) (A.length-I.start) (A.length-r)

end Burnside253.Paths.Track
