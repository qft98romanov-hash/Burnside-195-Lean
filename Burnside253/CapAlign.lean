-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CapAccess
import Burnside253.UnitReject
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}

theorem slide_cap_before (word : D=P++(List.replicate 113 a).flatten++Q)
    (late : P.length+92*a.length ≤ F.length)
    (rich : Square.Rich (nextRoots T hn) D q I) (short : I.width < a.length+q)
    (l : P.length < I.start) (h : I.stop < P.length+113*a.length) :
    ∃ J, Square.Rich (nextRoots T hn) D q J ∧ J.width < a.length+q ∧
      P.length < J.start ∧ J.start+21*q ≤ F.length := by
  suffices aux : ∀ d : ℕ, I.start ≤ d →
      ∃ J, Square.Rich (nextRoots T hn) D q J ∧ J.width < a.length+q ∧
        P.length < J.start ∧ J.start+21*q ≤ F.length by exact aux _ le_rfl
  intro d sz
  induction d generalizing I with
  | zero => omega
  | succ d ih =>
    have wide := rich.width
    by_cases yes : I.start+21*q ≤ F.length
    · exact ⟨I,rich,short,l,yes⟩
    let J : Span := ⟨I.start-a.length,I.width⟩
    have hit : Square.Rich (nextRoots T hn) D q J :=
      (cap_slide word).symm.rich rich (by omega) (by omega) (by simp only [J];omega) rfl
    exact ih hit short (by simp only [J];omega)
      (by unfold Span.stop at h; simp only [Span.stop,J];omega) (by simp only [J];omega)

theorem align_cap (word : D=P++(List.replicate 113 a).flatten++Q)
    (late : P.length+92*a.length ≤ F.length) (early : F.length ≤ P.length+94*a.length)
    (rich : Square.Rich (nextRoots T hn) D q I) (short : I.width < a.length+q)
    (l : P.length < I.start) (h : I.stop < P.length+113*a.length) :
    ∃ J, Square.Rich (nextRoots T hn) D q J ∧ J.width < a.length+q ∧
      P.length+3*a.length ≤ J.start ∧ J.start+21*q ≤ F.length ∧
      F.length+21*q ≤ J.stop+a.length := by
  obtain ⟨Z,rZ,sh,b,u⟩ := slide_cap_before word late rich short l h
  suffices aux : ∀ (d : ℕ) (B : Span), Square.Rich (nextRoots T hn) D q B →
      B.width < a.length+q → P.length < B.start → B.start+21*q ≤ F.length → F.length-B.start ≤ d →
      ∃ J, Square.Rich (nextRoots T hn) D q J ∧ J.width < a.length+q ∧
        P.length+3*a.length ≤ J.start ∧ J.start+21*q ≤ F.length ∧
        F.length+21*q ≤ J.stop+a.length by exact aux _ Z rZ sh b u le_rfl
  intro d
  induction d with
  | zero =>
    intro B rb _ _ x y
    have := (LetterBlock.bar rb).pos
    omega
  | succ d ih =>
    intro B rb small low under sz
    have wide := rb.width
    by_cases yes : F.length+21*q ≤ B.stop+a.length
    · exact ⟨B,rb,small,by unfold Span.stop at yes;omega,under,yes⟩
    let J : Span := ⟨B.start+a.length,B.width⟩
    have hit : Square.Rich (nextRoots T hn) D q J :=
      (cap_slide word).rich rb low (by unfold Span.stop;omega) (by simp only [J];omega) rfl
    unfold Span.stop at yes
    exact ih J hit small (by simp only [J];omega) (by simp only [J];omega) (by simp only [J];omega)
#print axioms align_cap
end Burnside253.Paths.WindowTurn
