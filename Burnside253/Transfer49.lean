-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CreditLabel

/-! A common block carries all clean lengths unchanged, including the
clean phase and both blocking letters. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
variable {m j a b d u r : ℕ} {F : Roots (Fin m × Bool)}
    {X Y : Wd m} {I J K : Span}

structure LetterBlock (X Y : Wd m) (a b d : ℕ) : Prop where
  left : a+d ≤ X.length
  right : b+d ≤ Y.length
  eq : ∀ i t, a ≤ i → i < a+d → i+b = t+a → X[i]? = Y[t]?

namespace LetterBlock
variable (h : LetterBlock X Y a b d)
include h

theorem symm : LetterBlock Y X b a d :=
  ⟨h.right,h.left,fun i t l r eq => (h.eq t i (by omega) (by omega) eq.symm).symm⟩

theorem marked (old : Marked F X u I j) (l : a < I.start) (r : I.stop < a+d)
    (s : I.start+b = J.start+a) (w : I.width = J.width) : Marked F Y u J j := by
  obtain ⟨x,c,rfl,run,t,lo,hi,clean⟩ := old
  obtain ⟨y,cy,py,align⟩ := F.translate c (I.start-1) (J.start-1)
  have len := h.right
  unfold Span.stop at r hi
  have e (k : ℕ) (hk : k ≤ I.width+1) :
      Y[J.start-1+k]? = X[I.start-1+k]? :=
    (h.eq _ _ (by omega) (by omega) (by omega)).symm
  have newrun : Run Y y J.start J.stop := by
    refine ⟨⟨by unfold Span.stop;omega,by unfold Span.stop;omega,?_⟩,?_,?_⟩
    · intro i li ui
      let k := i-(J.start-1)
      have ed : J.start-1+k = i := by unfold k;omega
      have copy := e k (by unfold Span.stop at ui;omega)
      rw [ed] at copy
      rw [copy,run.at_pos _ (by omega) (by unfold Span.stop at ui ⊢;omega),← ed,align]
    · intro i li
      have copy := e 0 (by omega)
      have f := align 0
      simp only [Nat.add_zero] at copy f
      rw [show i=J.start-1 by omega,copy,f]
      exact run.left _ (by omega)
    · have copy := e (I.width+1) le_rfl
      have f := align (I.width+1)
      rw [show J.start-1+(I.width+1)=J.stop by unfold Span.stop;omega,
          show I.start-1+(I.width+1)=I.stop by unfold Span.stop;omega] at copy f
      rw [copy,f]
      exact run.right
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le lo
  refine ⟨y,cy,py,newrun,J.start+z,by omega,by unfold Span.stop;omega,?_⟩
  apply (Line.clean_transfer py _).mpr clean
  intro t
  have f := align (z+t+1)
  rw [show J.start-1+(z+t+1)=J.start+z+t by omega,
      show I.start-1+(z+t+1)=I.start+z+t by omega] at f
  exact f

theorem rich (old : Square.Rich F X u I) (l : a < I.start) (r : I.stop < a+d)
    (s : I.start+b = J.start+a) (w : I.width = J.width) : Square.Rich F Y u J := by
  have hit : Marked F X u I 47 := by
    obtain ⟨x,c,rfl,rd,z⟩ := old
    exact ⟨x,c,rfl,rd,z⟩
  obtain ⟨x,c,rfl,rd,z⟩ := h.marked hit l r s w
  exact ⟨x,c,rfl,rd,z⟩

omit h in
theorem bar (old : Square.Rich F X u I) : Bar F X u I := by
  have wide := old.width
  obtain ⟨x,c,e,rd,_⟩ := old
  exact Bar.of_long (by omega) c e rd
end LetterBlock
end Burnside253.Paths.Track
