-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CapSpan
import Burnside253.UnitReject
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}

variable {N t : ℕ} {O : Config m} {v : ℕ → ℕ}

def HeavyCap (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 1 ≤ n)
    (W : Wd m) (l p u : ℕ) : Prop :=
  ∀ q I, Square.Rich (nextRoots T hn) W q I → l < I.start → I.stop < l+113*p → q ≤ u

theorem heavy_cap (ri : Square.Rich (nextRoots T hn) D q I) (l : P.length < I.start)
    (h : I.stop < P.length+113*a.length) :
    ∃ u J, Square.Rich (nextRoots T hn) D u J ∧ P.length < J.start ∧
      J.stop < P.length+113*a.length ∧ HeavyCap T hn D P.length a.length u := by
  classical
  let S (r : ℕ) := ∃ J, Square.Rich (nextRoots T hn) D r J ∧ P.length < J.start ∧
    J.stop < P.length+113*a.length
  let d := Nat.findGreatest S D.length
  have upper : HeavyCap T hn D P.length a.length d := by
    intro r J rj lo hi
    have b := (LetterBlock.bar rj).bound
    have m := rj.width
    unfold Span.stop at b
    by_contra! lt
    exact Nat.findGreatest_is_greatest (P:=S) lt (by omega) ⟨J,rj,lo,hi⟩
  have pos := (LetterBlock.bar ri).pos.trans_le (upper _ _ ri l h)
  obtain ⟨J,rj,lo,hi⟩ : S d := Nat.findGreatest_of_ne_zero (P:=S) (n:=D.length) rfl pos.ne'
  exact ⟨_,_,rj,lo,hi,upper⟩

theorem cap_short (ha : NewFree T a)
    (word : D=P++(List.replicate 113 a).flatten++Q)
    (ri : Square.Rich (nextRoots T hn) D q I)
    (low : P.length < I.start)
    (high : I.stop < P.length+113*a.length) : I.width < a.length+q := by
  obtain ⟨x,⟨c,hc,j,rfl⟩,rfl,r,_⟩ := ri
  have short := fresh_clip hn hc ha word
    (show FracPower a (List.replicate 113 a).flatten from ⟨113,List.infix_refl _⟩)
    r.toReads (by rw [length_flatten_replicate];unfold Span.stop at high ⊢;omega)
  rw [length_flatten_replicate] at short
  change I.width < a.length+c.length
  unfold Span.stop at short high
  omega

#print axioms cap_short
end Burnside253.Paths.WindowTurn
