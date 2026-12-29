-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SoftOneBridge
import Burnside253.SoftProtectTwo

/-! Use the far split mark as the third complete mark of the copy.
The two-middle case then has the same clearance as the three-middle
case, provided the right endpoint of the copy is used. -/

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


theorem AtShoulder.complete
    (cuts : CutsInside (mark.sheet F.length) c d r L 3)
    (cut : d = c+(U.length-π)) (arm : π < U.length) (no : ¬ArmReader T one X U)
    (receiver : Receiving T one X D (mark.sheet F.length) F.length c π d b)
    (sl : GridSlice D R c π L) (st : Stream12 T one W) (hw : Primitive W)
    (eq : R=F++ten W++G) (lo : F.length ≤ c) (hi : L ≤ F.length+10*W.length)
    (back : AtShoulder T one X U D (π+((mark.sheet F.length).hi ((mark.sheet F.length).ends d)-c))) :
    OneReturn T one X U D (mark.sheet F.length) F.length c π L d b := by
  let H := mark.sheet F.length
  refine ⟨cut,arm,no,cuts.first,cuts.index,cuts.low,cuts.high,receiver,?_,back⟩
  intro u v mk past
  have late := GridSlice.raw_exit (O:=plain D) (Y:=plain R) sl st eq lo hi mk past
  obtain ⟨z,hit,rfl,rfl⟩ := mk
  have data := Marks.mem_iff.mp hit
  apply lt_of_not_ge
  intro bad
  have more : H.lo (H.ends d) ≤ H.lo (H.ends d+2) :=
    (Nat.le_add_right _ _).trans ((next_cell H _).trans
      ((Nat.le_add_right _ _).trans (next_cell H _)))
  exact sl.soft_blocked (Y:=plain R) (j:=H.ends d+2) mark hw eq hi (cuts.low.trans more)
    cuts.high data.current data.run.toReads bad
    ((Nat.add_le_add_left (Nat.sub_le_sub_right cuts.high _) _).trans late.le)

theorem OneReturn.extend (h : OneReturn T one X U D H q c π L d b) (le : L ≤ l) :
    OneReturn T one X U D H q c π l d b :=
  ⟨h.cut,h.arm,h.no,h.edge,h.idx,h.first,h.last.trans le,h.receives,h.clear,h.result⟩

end Burnside253.Paths.Track
