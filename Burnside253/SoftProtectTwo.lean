-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SoftProtectFrame

/-! Equation (15) for exactly two whole marks in a non-free middle.
Both orientations use the strict end of the actual split mark. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
open Protect
variable {c π c' π' d e l r j t b b' : ℕ} {S H J K : Wd m}
    {mark : CyclicMark T one W a P Q i}

def AtShoulder (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (X U D : Wd m) (t : ℕ) : Prop :=
  ∃ K a, Sec72.Free (nextRoots T one).set 10 K ∧ ReturnAt T (U++K) a X D t

end Burnside253.Paths.Track
