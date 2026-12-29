-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.LineClip
import Burnside253.ViewCopy
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}

theorem first_bar (hc : Selection.Root T k c) (pos : c.length < a.length)
    (fy : FracPower a Y) (gy : FracPower (invRev c) Y) (long : 2*c.length < Y.length)
    (fx : FracPower a X) (gx : FracPower c X) (wide : 56*c.length < X.length)
    (word : D=P++(List.replicate 112 a).flatten++Q) :
    ∃ I, Bar (nextRoots T hn) D c.length I ∧ 51*c.length ≤ I.width ∧
      I.width+1 < a.length ∧ P.length+85*a.length < I.start ∧
      I.stop < P.length+90*a.length := by
  have short := negative_blocks hc pos fy gy long fx gx
  obtain ⟨L,R,s⟩ := pair_occurs (by omega) fx (by omega)
  let A := P++(List.replicate 87 a).flatten++L
  let B := R++(List.replicate 23 a).flatten++Q
  have e : D=A++X++B := by
    rw [word,show 112=87+(2+23) by decide,flatten_replicate_add,flatten_replicate_add,←s]
    simp only [A,B,List.append_assoc]
  have sizes := congrArg List.length s
  rw [List.length_append,List.length_append,length_flatten_replicate] at sizes
  have place : A.length=P.length+87*a.length+L.length := by
    rw [show A=P++(List.replicate 87 a).flatten++L from rfl,List.length_append,
      List.length_append,length_flatten_replicate]
  obtain ⟨q,read⟩ := (frac_iff hc.prim A X B).mp gx
  rw [←e] at read
  obtain ⟨l,r,hl,hr,run⟩ := Windows.maximal read
  have small := clip_line hc pos fy gy long word
    (show FracPower a (List.replicate 112 a).flatten from ⟨112,List.infix_refl _⟩)
    run.toReads (by rw [length_flatten_replicate];omega)
  rw [length_flatten_replicate] at small
  let I : Span := ⟨l,r-l⟩
  have length : 51*c.length ≤ I.width := by change _ ≤ r-l;omega
  have current : (nextRoots T hn).family.current (lineOf c hc.prim q) := ⟨_,hc,q,rfl⟩
  have bar : Bar (nextRoots T hn) D c.length I := by
    apply Square.Bar.of_long (p:=c.length) (by omega) current rfl
    change Run D _ l (l+(r-l))
    rw [Nat.add_sub_of_le (by omega : l≤r)]
    exact run
  refine ⟨I,bar,length,?_,?_,?_⟩
  · change r-l+1 < _;omega
  · change _ < l;omega
  · change l+(r-l) < _;omega

theorem align_bar (word : D=P++(List.replicate 112 a).flatten++Q)
    (late : P.length+92*a.length ≤ F.length) (early : F.length ≤ P.length+94*a.length)
    (bar : Bar (nextRoots T hn) D q I) (wide : 51*q ≤ I.width)
    (short : I.width+1 < a.length) (l : P.length+85*a.length < I.start)
    (under : I.start+21*q ≤ F.length) :
    ∃ J, Bar (nextRoots T hn) D q J ∧ 51*q ≤ J.width ∧ J.width+1 < a.length ∧
      P.length+85*a.length < J.start ∧ J.start+21*q ≤ F.length ∧
      F.length+21*q ≤ J.stop+a.length := by
  suffices aux : ∀ d : ℕ, F.length-I.start ≤ d →
      ∃ J, Bar (nextRoots T hn) D q J ∧ 51*q ≤ J.width ∧ J.width+1 < a.length ∧
        P.length+85*a.length < J.start ∧ J.start+21*q ≤ F.length ∧
        F.length+21*q ≤ J.stop+a.length by exact aux _ le_rfl
  intro d sz
  induction d generalizing I with
  | zero =>
    have := bar.pos
    omega
  | succ d ih =>
    by_cases yes : F.length+21*q ≤ I.stop+a.length
    · exact ⟨I,bar,wide,short,l,under,yes⟩
    obtain ⟨J,h,s,w⟩ := bar.next_power word (by omega) (by unfold Span.stop;omega)
    unfold Span.stop at yes
    exact ih h (by omega) (by omega) (by omega) (by omega) (by omega)
#print axioms first_bar
#print axioms align_bar
end Burnside253.Paths.WindowTurn
