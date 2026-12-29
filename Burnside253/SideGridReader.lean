-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideGridSoft
import Burnside253.ReaderEdge

/-! The part of the actual operand reading up to the inner edge of the
arm is on the cyclic stream and consumes strictly less than twelve periods. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}

def ArmReader (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n) (X U : Wd m) : Prop :=
  ∃ z i j, (nextRoots T one).family.current z ∧ Reads X z i j ∧
    i < U.length ∧ U.length < i+12*z.p ∧ (U.length+36*z.p ≤ j ∨ ReaderBound (nextRoots T one) X i j z.p) ∧ 2*i+87*z.p ≤ 2*j

end Burnside253.Paths.Track
