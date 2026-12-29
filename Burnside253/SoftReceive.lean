-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SoftTally

/-! Equality at a receiving end yields two actual distinct splits
or a last mark untouched in both source and operand. -/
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

def BothSplits (H : Grid) (q b c : ℕ) : Prop :=
  q < b ∧ b < c ∧ H.starts b = H.ends b+1 ∧ H.starts c = H.ends c+1 ∧
    H.ends c = H.starts b

def Receiving (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (X D : Wd m) (H : Grid) (q c π d b : ℕ) : Prop :=
  (BothSplits H q b c ∧ H.whole c d = 0) ∨
  (c=q ∧ 2 ≤ H.whole c d ∧
    ∀ l r, eitherMark (nextRoots T one) D X l r →
      r ≤ π+(H.lo (H.ends d-1)-c) ∨ π+(H.hi (H.ends d-1)-c) ≤ l)

theorem side_splits (mark : CyclicMark T one W a P Q i) (eq : Z=F++ten W++G)
    (side : Geometry.Side (nextRoots T one).family Z b c)
    (bound : c ≤ F.length+10*W.length) (first : F.length ≤ b) (last : b ≤ c)
    (full : (mark.sheet F.length).starts c = (mark.sheet F.length).ends b+2) :
    BothSplits (mark.sheet F.length) F.length b c := by
  let H := mark.sheet F.length
  have empty : H.ends c ≤ H.starts b := by
    by_contra! bad
    have hit := (H.contains_iff (a:=b) (b:=c) (i:=H.starts b)).mpr ⟨le_rfl,bad⟩
    have gate := mark.mark_gate (r:=H.starts b) eq (hit.2.2.trans bound)
    have stop := face_before side gate hit.2.1
    have width : 10*a.length ≤ H.width := mark.start
    have endp := hit.2.2
    change c < H.lo (H.starts b)+10*a.length at stop
    unfold Grid.hi at endp
    omega
  change H.starts c = H.ends b+2 at full
  have := H.starts_le_ends_add_one b
  have := H.starts_le_ends_add_one c
  have zero : H.starts F.length = 0 := sheet_zero mark _
  change BothSplits H F.length b c
  unfold BothSplits
  have pos : F.length < b := lt_of_le_of_ne first (by intro h;rw [h] at zero;omega)
  have lt : b < c := lt_of_le_of_ne last (by intro h;rw [←h] at full;omega)
  omega

namespace Tally
variable (h : Tally mark F X U D Z c π L d b)
include h

theorem receive (eq : Z=F++ten W++G) (bound : c ≤ F.length+10*W.length)
    (edge : d < L) (no : ¬ArmReader T one X U)
    (full : (mark.sheet F.length).ends d = (mark.sheet F.length).ends b + 2) :
    Receiving T one X D (mark.sheet F.length) F.length c π d b := by
  rcases h.account with ⟨lo,hi,side,_,quiet⟩|⟨cut,give⟩
  · have := quiet no
    have := h.result.base
    exact .inl ⟨side_splits mark eq side bound lo hi (by omega),by unfold Grid.whole;omega⟩
  refine .inr ⟨cut,?_,give edge no full⟩
  rw [Grid.whole,cut,sheet_zero];omega

theorem source (eq : Z=F++ten W++G) (bound : c ≤ F.length+10*W.length)
    (edge : d < L)
    (full : (mark.sheet F.length).ends d = (mark.sheet F.length).ends b + 4) :
    Donor T one X U c π d (mark.sheet F.length) ∧
      ((BothSplits (mark.sheet F.length) F.length b c ∧ (mark.sheet F.length).whole c d=2) ∨
      (c=F.length ∧ 4 ≤ (mark.sheet F.length).whole c d)) := by
  refine ⟨h.donate edge full,?_⟩
  rcases h.account with ⟨lo,hi,side,cap,_⟩|⟨cut,_⟩
  · have := h.result.base
    exact .inl ⟨side_splits mark eq side bound lo hi (by omega),by unfold Grid.whole;omega⟩
  refine .inr ⟨cut,?_⟩
  rw [Grid.whole,cut,sheet_zero];omega
end Tally
end Burnside253.Paths.Track

