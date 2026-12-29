-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.DonorPiece

/-! The cell two positions beyond the receiving cut is exactly
the last whole cell on the donor arm. Recover its physical end
in the old word and carry the actual return across this cut. -/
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
variable {x₀ : Line (Fin m × Bool)} {z z' : ℕ}

variable {A₁ A₂ : Prop}

theorem Room.bridge (rm : Room H H' L c c' d e b b' A₁ A₂)
    (nil : H.whole d (L-e)=0) (no : ¬A₁)
    (cut : d=c+(U.length-π)) (arm : π < U.length)
    (mid : d+M.length+e=L)
    (donor : Donor T one Z (invRev V) c' π' e H')
    (early : l < π'+(H'.lo (H'.ends e-1)-c')) :
    ∃ E, E <+: V ∧ 0 < E.length ∧ l+E.length ≤ V.length ∧
      c ≤ H.lo (H.ends d) ∧ H.hi (H.ends d+2) ≤ L-c' ∧
      H.ends d+2 < H.size ∧ (U++M).length ≤ π+(H.lo (H.ends d+2)-c) ∧
      π+(H.hi (H.ends d+2)-c) ≤ (U++M).length+E.length := by
  obtain ⟨idx,low,high,_,_,sum⟩ := rm.extra nil no
  obtain ⟨de,dd,ce,cd,tot,_⟩ := rm.reverse.tight no (rm.same.symm.trans nil)
  have sz := rm.mirror.size
  have adj := (rm.inside (t:=0) dd.ge (by omega) cd ce (by omega)).last.2
  have last : L-e < H.lo (H.ends d+2) := adj.trans_le (next_cell H _)
  have fin : H.hi (H.ends d+2) ≤ L-c' :=
    (next_cell H _).trans ((Nat.le_add_right _ H.width).trans high)
  obtain ⟨two,len,_⟩ := donor
  rw [FreeGroup.invRev_length] at len
  unfold Grid.whole at two
  obtain ⟨_,base,stop⟩ := (H'.contains_iff (a:=c') (b:=e)
    (i:=H'.ends e-1)).mpr ⟨by omega,by omega⟩
  have endp := (rm.mirror.at_pair (H.ends d+2) (H'.ends e-1) (by omega)).2
  have wide := H'.pos
  unfold Grid.hi at stop
  let t := e-H'.lo (H'.ends e-1)
  have fit : l+t ≤ V.length := by unfold t;omega
  refine ⟨V.take t,List.take_prefix _ _,?_,?_,low,fin,by omega,?_,?_⟩
  · rw [List.length_take];unfold t at *;omega
  · rw [List.length_take];omega
  · rw [List.length_append];omega
  rw [List.length_append,List.length_take,Nat.min_eq_left (show t ≤ V.length by omega)]
  unfold t;omega

theorem Room.shoulder (rm : Room (mark.sheet F.length) H' L c c' d e b b' A₁ A₂)
    (nil : (mark.sheet F.length).whole d (L-e)=0) (no : ¬A₁)
    (cut : d=c+(U.length-π)) (arm : π < U.length)
    (mid : d+M.length+e=L)
    (donor : Donor T one Z (invRev V) c' π' e H')
    (early : l < π'+(H'.lo (H'.ends e-1)-c'))
    (cur : (nextRoots T one).family.current x₀) (rd : Reads Z x₀ l r)
    (near : (invRev V).length < l+12*x₀.p)
    (tail : TailWitness T one Z X (invRev V) (invRev M) U x₀.p r)
    (lb : 233 ≤ n) (fixed : X ∈ Decided.fixedWords T)
    (word : D=U++M++V) (old : D ∈ T.Can k)
    (sl : GridSlice D R c π (L-c')) (eq : R=F++ten W++G) (hw : Primitive W)
    (hi : L-c' ≤ F.length+10*W.length) :
    AtShoulder T one X U D
      (π+((mark.sheet F.length).hi ((mark.sheet F.length).ends d)-c)) := by
  obtain ⟨E,pre,pos,fit,lo,fin,good,start,stop⟩ := rm.bridge nil no cut arm mid donor early
  obtain ⟨A,B,C,a,S,I,free,wordX,ready,lg,up,cls,pwr,price⟩ :=
    tail.extension lb fixed cur rd near pre pos fit
  obtain ⟨P₀,Q₀,R₀,corr⟩ := ready.exists_corresponding rfl
  have base : U++M++E <+: D := by
    obtain ⟨Y,h⟩ := pre
    exact ⟨Y,by rw [List.append_assoc,h,word]⟩
  exact ⟨A,a,free,B,C,S,P₀,Q₀,R₀,wordX,lg,up,ready,corr,
    Protect.residual (j:=(mark.sheet F.length).ends d) (Y:=plain R)
      ready corr old base cls pwr price sl mark hw eq hi lo fin good start stop⟩

end Burnside253.Paths.Track

