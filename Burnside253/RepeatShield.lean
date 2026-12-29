-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.RepeatFrame

/-! Left extensions of a marked occurrence before and after a turn. -/
namespace Burnside253.Repeat
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c BurnsideOdd.Ind
open FreeGroup (invRev)
open Pack10 Paths
variable {m n i : ℕ} {T : TowerFull m n 10 0 (i : ℕ∞)} {D : RankData m}
variable {a b A B E F H J L P Q R U V W X Y Z : Wd m}
variable {k d budget : ℕ}

/-- Of any leftward continuation, at most eleven periods need
come from outside the original rotation preceding the cut. -/
def Shield (b H U Z P : Wd m) : Prop :=
  ∀ X, X <:+ P → FracPower b X →
    ∃ J, J <:+ X ∧ J <:+ H++U++Z++H ∧ X.length ≤ J.length + 11*b.length

/-- The last (possibly truncated) reserve is excluded from the score. -/
def Protected (S : Set (Wd m)) (b H U Z P : Wd m) (budget : ℕ) : Prop :=
  Shield b H U Z P ∧ ∃ L J, P=L++J ∧ J <:+ H ∧ 0 < J.length ∧ score S L ≤ budget

namespace Frame

variable (w : Frame T D b H U Z k d)
include w

theorem start (L : Wd m) :
    Protected (current T D) b H U Z (L++(H++U++Z)++H) (score (current T D) (L++(H++U++Z))) := by
  refine ⟨?_,_,_,rfl,List.suffix_refl _,by rw [w.h_size];have := w.root.prim.length_pos;omega,le_rfl⟩
  intro X suf read
  have tail : H++U++Z++H <:+ L++(H++U++Z)++H := ⟨L,by rw [← List.append_assoc]⟩
  by_cases le : X.length ≤ (H++U++Z++H).length
  · exact ⟨X,List.suffix_refl _,List.suffix_of_suffix_length_le suf tail le,by omega⟩
  have read' := Sec72.fracPower_infix read (List.suffix_of_suffix_length_le tail suf (by omega)).isInfix
  have g : H++U++Z++H <:+: prod (H++U++Z) 2 := by
    rw [prod,S41.pow_two]
    exact (show H++U++Z++H <+: (H++U++Z)++(H++U++Z) from ⟨U++Z,by simp only [List.append_assoc]⟩).isInfix
  have := w.no_lap read' g
  rw [List.length_append] at this
  have := w.h_size
  omega

/-- A b-reading and a reading of b in the reverse orientation
cannot share one whole period in any rotations. -/
theorem opposed (r : FracPower b X) (s : FracPower b (invRev X)) : X.length < b.length := by
  by_contra! lt
  let Y := X.take b.length
  have y : Y.length=b.length := by rw [List.length_take,Nat.min_eq_left lt]
  have sub : Y <:+: X := (List.take_prefix ..).isInfix
  obtain ⟨i,ei⟩ := Sec72.eq_rotate_pow_of_frac (k:=1)
    (Sec72.fracPower_infix r sub) (by omega)
  obtain ⟨j,ej⟩ := Sec72.eq_rotate_pow_of_frac (k:=1)
    (Sec72.fracPower_infix s (S41.infix_invRev sub)) (by rw [FreeGroup.invRev_length]; omega)
  simp only [List.replicate_one,List.flatten_singleton] at ei ej
  apply Hub.rotate_ne_invRev w.root.prim w.root.red i j
  rw [←ei,←ej,FreeGroup.invRev_invRev]

theorem reverse_suffix (g : FracPower b (invRev V)) (long : b.length ≤ V.length)
    (sx : X <:+ P++V) (read : FracPower b X) : X.length < b.length := by
  have t := List.suffix_append P V
  rcases le_total X.length V.length with l|l
  · exact w.opposed read (Sec72.fracPower_infix g
      (S41.infix_invRev (List.suffix_of_suffix_length_le sx t l).isInfix))
  have f := w.opposed (Sec72.fracPower_infix read
    (List.suffix_of_suffix_length_le t sx l).isInfix) g
  omega

theorem reverse_tail (g : FracPower b (invRev V)) (long : b.length ≤ V.length)
    (e : Sec72.Free (current T D) 10 E)
    (sx : X <:+ P++V++E) (read : FracPower b X) : X.length < 11*b.length := by
  obtain ⟨Y,h⟩ := sx
  rcases List.append_eq_append_iff.mp h with ⟨J,h1,h2⟩|⟨J,h1,h2⟩
  · have u := w.reverse_suffix g long (show J <:+ P++V from ⟨Y,h1.symm⟩)
      (Sec72.fracPower_infix read (show J <+: X from ⟨E,h2.symm⟩).isInfix)
    have b := Sec72.Free.bnd w.rot w.member e E List.infix_rfl
      (Sec72.fracPower_infix read (show E <:+ X from ⟨J,h2.symm⟩).isInfix)
    rw [h2,List.length_append]
    omega
  · have b := Sec72.Free.bnd w.rot w.member e X (show X <:+ E from ⟨J,h2.symm⟩).isInfix read
    omega

theorem shield_after (g : FracPower b (invRev V)) (long : b.length ≤ V.length)
    (e : Sec72.Free (current T D) 10 E)
    (sub : R <:+ Z++H) : Shield b H U Z (P++V++E++R) := by
  intro X suf read
  have tail : R <:+ H++U++Z++H := sub.trans ⟨H++U,by simp only [List.append_assoc]⟩
  obtain ⟨Y,h⟩ := suf
  rcases List.append_eq_append_iff.mp h with ⟨J,h1,h2⟩|⟨J,h1,h2⟩
  · have u := w.reverse_tail g long e (show J <:+ P++V++E from ⟨Y,h1.symm⟩)
      (Sec72.fracPower_infix read (show J <+: X from ⟨R,h2.symm⟩).isInfix)
    exact ⟨R,⟨J,h2.symm⟩,tail,by rw [h2,List.length_append];omega⟩
  exact ⟨X,List.suffix_refl _,(show X <:+ R from ⟨J,h2.symm⟩).trans tail,by omega⟩

/-- A maximal extension still leaves room for a type-2 turn. -/
theorem room (sh : Shield b H U Z P) (suf : X <:+ P)
    (pre : Y <+: Z++H++F) (r : FracPower b (X++U++Y)) :
    (X++U++Y).length+31*b.length ≤ n*b.length := by
  have right := w.right_room (F:=F) (Sec72.fracPower_infix r
    (show U++Y <:+ X++U++Y from ⟨X,by simp only [List.append_assoc]⟩).isInfix) pre
  have ry : Y <+: Z++H := List.prefix_of_prefix_length_le pre (List.prefix_append ..)
    (by rw [List.length_append,w.h_size]; omega)
  obtain ⟨J,jx,jp,ll⟩ := sh X suf (Sec72.fracPower_infix r (List.infix_append_left.trans List.infix_append_left))
  have mid : FracPower b (J++U++Y) := by
    obtain ⟨A,e⟩ := jx
    exact Sec72.fracPower_infix r (show J++U++Y <:+ X++U++Y from ⟨A,by simp only [← List.append_assoc,e]⟩).isInfix
  have sub : J++U++Y <:+: prod (H++U++Z) 3 := by
    obtain ⟨A,e⟩ := jp
    obtain ⟨B,g⟩ := ry
    refine ⟨A,B++U++Z,?_⟩
    rw [prod,Sec72.flatten_replicate_succ,S41.pow_two]
    simp only [List.append_assoc]
    simp only [List.append_assoc] at e g
    rw [←List.append_assoc A,e]
    simp only [List.append_assoc]
    rw [←List.append_assoc Y,g]
    simp only [List.append_assoc]
  have cap := w.bound 3 b _ w.member mid sub
  have z : (n-42)*b.length+42*b.length=n*b.length := by
    have := w.lower
    rw [← Nat.add_mul,show n-42+42=n by omega]
  simp only [List.length_append] at cap ⊢
  omega

end Frame
end Burnside253.Repeat
