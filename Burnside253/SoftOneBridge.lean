import Burnside253.SoftOneResult
import Burnside253.SoftProtectResidual
import Burnside253.SoftCases
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain entry live State)
open Windows.Terminal (endOK back delta)
open Square (Bar Span)
variable {m n k i j N s t u v q c d π l r b e L c' π' f : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n}
    {O Y O' Y' : Config m} {p p' : ℕ → ℕ} {A B : Chain} {x : State}
    {g : Cube T (withRoots T) one N p O}
    {P Q a W F G X Z U M V R D : Wd m} {H H' : Grid}
    {mark : CyclicMark T one W a P Q i}
variable {b' : ℕ}

/-- The inherited cut is in the interior of I, followed by three
whole cells. All lengths other than the final turn are output
coordinates. The final prefix belongs to the original word D. -/
structure OneReturn (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (X U D : Wd m) (H : Grid) (q c π L d b : ℕ) : Prop where
  cut : d = c+(U.length-π)
  arm : π < U.length
  no : ¬ArmReader T one X U
  edge : H.lo (H.ends d) < d ∧ d < H.hi (H.ends d)
  idx : H.ends d + 3 < H.size
  first : c ≤ H.lo (H.ends d)
  last : H.hi (H.ends d+3) ≤ L
  receives : Receiving T one X D H q c π d b
  clear : ∀ l r, Marks.marked (nextRoots T one).family D l r → π ≤ l →
    π+(H.lo (H.ends d+2)-c) < l
  result : ∃ K a, Sec72.Free (nextRoots T one).set 10 K ∧
    Protect.ReturnAt T (U++K) a X D (π+(H.hi (H.ends d)-c))

theorem Room.chosen {A₁ A₂ : Prop} (h : Room H H' L c c' d e b b' A₁ A₂)
    (num : H.whole d (L-e)=3) :
    H.ends b+3 ≤ H.starts d ∨ H'.ends b'+3 ≤ H'.starts e := by
  have := h.total
  have := h.reverse.space
  rw [h.mirror.middle (by omega)] at num
  omega

end Burnside253.Paths.Track
