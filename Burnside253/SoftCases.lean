-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SoftInside
import Burnside253.SoftReceive
import Burnside253.SoftOneThree

/-! The three possible middle counts are 0, 2 and 3.
Package all equality data for the first two cases. -/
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

def Giving (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n) (X U : Wd m)
    (H : Grid) (q c π d b : ℕ) : Prop :=
  Donor T one X U c π d H ∧
    ((BothSplits H q b c ∧ H.whole c d=2) ∨ (c=q ∧ 4 ≤ H.whole c d))

def LevelZero (mark : CyclicMark T one W a P Q i)
    (X Z U M V D R F G : Wd m) (c π c' π' d e b b' : ℕ) : Prop :=
  let H := mark.sheet F.length
  let J := mark.rev.sheet (invRev G).length
  H.whole d (R.length-e) = 0 ∧ Sec72.Free (nextRoots T one).set 10 M ∧
  π < U.length ∧ π' < V.length ∧
  CutsInside H c d (R.length-e) (R.length-c') 1 ∧
  H.ends b+J.ends b'+8=H.size ∧
  ((Giving T one X U H F.length c π d b ∧
    ¬ArmReader T one (invRev Z) (invRev V) ∧
    Receiving T one (invRev Z) (invRev D) J (invRev G).length c' π' e b') ∨
   (Giving T one (invRev Z) (invRev V) J (invRev G).length c' π' e b' ∧
    ¬ArmReader T one X U ∧ Receiving T one X D H F.length c π d b))

def LevelTwo (mark : CyclicMark T one W a P Q i)
    (X Z U M V D R F G : Wd m) (c π c' π' d e b b' : ℕ) : Prop :=
  let H := mark.sheet F.length
  let J := mark.rev.sheet (invRev G).length
  H.whole d (R.length-e) = 2 ∧ ¬Sec72.Free (nextRoots T one).set 10 M ∧
  π < U.length ∧ π' < V.length ∧
  ¬ArmReader T one X U ∧ ¬ArmReader T one (invRev Z) (invRev V) ∧
  CutsInside H c d (R.length-e) (R.length-c') 3 ∧
  H.ends b+J.ends b'+8=H.size ∧
  Receiving T one X D H F.length c π d b ∧
  Receiving T one (invRev Z) (invRev D) J (invRev G).length c' π' e b'

def LevelThree (mark : CyclicMark T one W a P Q i)
    (X Z U M V D R F G : Wd m) (c π c' π' d e : ℕ) : Prop :=
  let H := mark.sheet F.length
  H.whole d (R.length-e) = 3 ∧
  ¬ArmReader T one X U ∧ ¬ArmReader T one (invRev Z) (invRev V) ∧
  (π < U.length ∨ π' < V.length) ∧
  (π < U.length → ThreeMiddle mark (plain D) (plain R) F G U M V c π (R.length-e)) ∧
  (π' < V.length → ThreeMiddle mark.rev (plain (invRev D)) (plain (invRev R))
    (invRev G) (invRev F) (invRev V) (invRev M) (invRev U) c' π' (R.length-d)) ∧
  (U.length ≤ π → Far T one (invRev D) (D.length-π)) ∧
  (V.length ≤ π' → Far T one D (D.length-π'))

namespace Spread
variable (h : Spread mark X Z U M V D R F G c π c' π' d e b b')
include h
local notation "H₁" => mark.sheet F.length
local notation "H₂" => mark.rev.sheet (List.length (invRev G))

theorem inv_eq : invRev R = invRev G++ten (invRev W)++invRev F := by
  simp only [h.eq,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]

theorem endp' : R.length-c ≤ (invRev G).length+10*(invRev W).length := by
  have len : R.length=F.length+10*W.length+G.length := by
    rw [h.eq,List.length_append,List.length_append,ten,length_flatten_replicate]
  have := h.low
  rw [FreeGroup.invRev_length,FreeGroup.invRev_length]
  omega

theorem three (shape : SoftShape T one X Z U M V)
    (no : ¬ArmReader T one X U ∧ ¬ArmReader T one (invRev Z) (invRev V))
    (count : (H₁).whole d (R.length-e)=3) :
    LevelThree mark X Z U M V D R F G c π c' π' d e := by
  obtain ⟨lo,hi,ord,early,late⟩ := h.zone
  have west := h.west
  have len := h.len
  have bound := h.order
  refine ⟨count,no.1,no.2,h.at_least_one shape,?_,?_,?_,?_⟩
  · intro arm
    refine ⟨h.slice.reduce_end (by omega) (by omega),h.word,h.eq,h.hw,h.st,h.low,
      le_trans (by omega) h.endp,arm.le,late,?_⟩
    rw [←h.cuts.1,count]
  · intro arm
    refine ⟨h.reverse.reduce_end (by omega) (by omega),?_,h.inv_eq,S41.primitive_invRev h.hw,
      stream12_back h.st,?_,le_trans (by omega) h.endp',?_,?_,?_⟩
    · change invRev D = _
      simp only [h.word,FreeGroup.invRev_append,List.append_assoc]
    · rw [FreeGroup.invRev_length];exact h.high
    · rw [FreeGroup.invRev_length];exact arm.le
    · have := h.cuts.1
      have := h.east
      rw [FreeGroup.invRev_length,FreeGroup.invRev_length]
      omega
    rw [(show (invRev V).length=V.length from FreeGroup.invRev_length),←h.cuts.2,←h.room.same,count]
  · intro gone
    have := (h.room.absent no.2 (by have := h.cuts.1;omega) count.le).1
    apply h.wallL.resolve_left
    intro cut
    rw [cut,sheet_zero] at this
    omega
  intro gone
  have := (h.room.reverse.absent no.1 (by have := h.cuts.2;omega)
    (h.room.same.symm.trans count).le).1
  apply h.wallR.resolve_left
  intro cut
  rw [cut,←(show (invRev G).length=G.length from FreeGroup.invRev_length),sheet_zero] at this
  omega

end Spread
end Burnside253.Paths.Track
