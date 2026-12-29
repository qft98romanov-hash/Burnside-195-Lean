import Burnside253.SoftNumbers
import Burnside253.SoftOneCost
-- SPDX-License-Identifier: GPL-3.0-only

/-! Classify the middle by whole marks. A missing arm gives an
actual one-sided window in the other orientation. -/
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

def OneSafe (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n) (X Z U M V : Wd m) : Prop :=
  (OneWindow T one U M V ∨ OneWindow T one (invRev V) (invRev M) (invRev U)) →
    ¬ArmReader T one X U ∧ ¬ArmReader T one (invRev Z) (invRev V)

namespace Spread
variable (h : Spread mark X Z U M V D R F G c π c' π' d e b b')
include h
local notation "H₁" => mark.sheet F.length
local notation "H₂" => mark.rev.sheet (List.length (invRev G))


theorem upper (shape : SoftShape T one X Z U M V) :
    (H₁).whole d (R.length-e) ≤ 3 := by
  obtain ⟨lo,hi,ord,early,late⟩ := h.zone
  by_contra! bad
  unfold Grid.whole at bad
  obtain ⟨idx,l,r⟩ := ((H₁).contains_iff (a:=d) (b:=R.length-e)
    (i:=(H₁).starts d+3)).mpr ⟨by omega,by omega⟩
  have l₀ := (((H₁).contains_iff (a:=d) (b:=R.length-e)
    (i:=(H₁).starts d)).mpr ⟨le_rfl,by omega⟩).2.1
  have out := shape.layout.arm (O:=plain D) (Y:=plain R) h.slice mark h.eq h.word
    h.hw h.endp idx (lo.trans l₀) (r.trans (Nat.sub_le_sub_left hi _))
  omega

theorem empty (free : Sec72.Free (nextRoots T one).set 10 M) :
    (H₁).whole d (R.length-e) = 0 := by
  obtain ⟨lo,hi,ord,early,late⟩ := h.zone
  by_contra! bad
  unfold Grid.whole at bad
  obtain ⟨idx,l,r⟩ := ((H₁).contains_iff (a:=d) (b:=R.length-e)
    (i:=(H₁).starts d)).mpr ⟨le_rfl,by omega⟩
  have out := GridSlice.free_piece (O:=plain D) (Y:=plain R) h.slice mark h.eq h.word
    free idx (lo.trans l) (r.trans (Nat.sub_le_sub_left hi _)) (by omega)
  omega

theorem singleR (gone : V.length ≤ π') (arm : π ≤ U.length) :
    OneWindow T one U M V := by
  have ec : c' = e := by have := h.cuts.2;omega
  obtain ⟨min₁,min₃⟩ := h.room.reverse.gone ec
  rw [←h.room.same,←ec,h.cuts.1] at min₁ min₃
  refine ⟨plain D,plain R,c,π,R.length-c',F,W,G,a,P,Q,i,mark,h.slice,h.word,h.eq,
    h.hw,h.st,h.low,h.endp,arm,?_,min₁,?_⟩
  · have := h.len
    rw [h.west];omega
  rw [h.west]
  rcases h.wallR with edge|far
  · right
    apply min₃
    rw [edge,←(show (invRev G).length=G.length from FreeGroup.invRev_length),sheet_zero]
  exact .inl far

theorem singleL (gone : U.length ≤ π) (arm : π' ≤ V.length) :
    OneWindow T one (invRev V) (invRev M) (invRev U) := by
  have dc : c = d := by have := h.cuts.1;omega
  obtain ⟨min₁,min₃⟩ := h.room.gone dc
  rw [h.room.same,←dc,h.cuts.2] at min₁ min₃
  have high : R.length-c ≤ G.length+10*W.length := by
    have len : R.length=F.length+10*W.length+G.length := by
      rw [h.eq,List.length_append,List.length_append,ten,length_flatten_replicate]
    have := h.low
    omega
  refine ⟨plain (invRev D),plain (invRev R),c',π',R.length-c,invRev G,invRev W,invRev F,
    invRev a,invRev P,invRev Q,_,mark.rev,h.reverse,?_,?_,S41.primitive_invRev h.hw,
    stream12_back h.st,?_,?_,?_,?_,?_,?_⟩
  · change invRev D = _
    simp only [h.word,FreeGroup.invRev_append,List.append_assoc]
  · change invRev R = _
    simp only [h.eq,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]
  · rw [FreeGroup.invRev_length];exact h.high
  · rwa [FreeGroup.invRev_length,FreeGroup.invRev_length]
  · rwa [FreeGroup.invRev_length]
  · have := h.len
    rw [h.east,FreeGroup.invRev_length,FreeGroup.invRev_length];omega
  · rw [(show (invRev V).length=V.length from FreeGroup.invRev_length)];exact min₁
  rw [h.east,(show (invRev V).length=V.length from FreeGroup.invRev_length)]
  rcases h.wallL with edge|far
  · right
    apply min₃
    rw [edge,sheet_zero]
  exact .inl far

theorem at_least_one (shape : SoftShape T one X Z U M V) :
    π < U.length ∨ π' < V.length := by
  by_contra! none
  have cd : c=d := by have := h.cuts.1; omega
  have ce : c'=e := by have := h.cuts.2; omega
  have a₁ := h.room.first.base
  have a₂ := h.room.last.base
  have tot := h.room.total
  have top := h.upper shape
  have sp := h.room.reverse.space
  rw [h.room.mirror.middle (by omega),←cd,←ce] at top
  omega

end Spread
end Burnside253.Paths.Track
