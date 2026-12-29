import Burnside253.DonorTailOrigin
import Burnside253.SoftMatched
import Burnside253.FastRank
import Burnside253.SoftRawFlat
import Burnside253.SoftOneOff
import Burnside253.SoftProtectReturn
-- SPDX-License-Identifier: GPL-3.0-only

/-! The donor leaves two marks beyond the adjacent pair of cuts.
The remaining obstruction is to construct the returned prefix at
the receiving end, in one of two orientations. -/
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

theorem Room.extra {A₁ A₂ : Prop} (rm : Room H H' L c c' d e b b' A₁ A₂)
    (nil : H.whole d (L-e)=0) (no : ¬A₁) :
    H.ends d + 3 < H.size ∧ c ≤ H.lo (H.ends d) ∧ H.hi (H.ends d+3) ≤ L-c' ∧
    H.lo (H.ends d) < d ∧ d < H.hi (H.ends d) ∧
    H.ends d + H'.ends e + 2 = H.size := by
  obtain ⟨de,dd,ce,cd,sum,_⟩ := rm.reverse.tight no (rm.same.symm.trans nil)
  have sz := rm.mirror.size
  have adj := rm.inside (t:=0) dd.ge (by omega) cd ce (by omega)
  have totals : H.ends d + H'.ends e + 2 = H.size := by omega
  have := rm.last.base
  have := rm.order
  have := rm.mirror.complement (show c' ≤ L by omega)
  have r := H.ends_spec.mp (show H.ends d+3 < H.ends (L-c') by omega)
  exact ⟨r.1,adj.low,r.2,adj.first.1,adj.first.2,totals⟩

namespace Spread
variable (h : Spread mark X Z U M V D R F G c π c' π' d e b b')
include h
local notation "H₁" => mark.sheet F.length
local notation "H₂" => mark.rev.sheet (List.length (invRev G))

theorem positive (zero : LevelZero mark X Z U M V D R F G c π c' π' d e b b') :
    0 < M.length ∧ d+M.length+e=R.length := by
  obtain ⟨nil,_,west,east,inside,_⟩ := zero
  have a₁ := h.west
  have a₂ := h.len
  have ord := h.order
  obtain ⟨lc,rc⟩ := h.cuts
  have edge : d < R.length-e := inside.first.2.trans_le
    ((next_cell (mark.sheet F.length) _).trans inside.last.1.le)
  omega

end Spread
end Burnside253.Paths.Track
