-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CapBest
import Burnside253.UnitReject
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}

variable {N t : ℕ} {O : Config m} {v : ℕ → ℕ}

theorem cap_slide
    (word : D=P++(List.replicate 113 a).flatten++Q) :
    LetterBlock D D P.length (P.length+a.length) (113*a.length-a.length) :=
  Index.block_shift (O:=⟨D,fun _ => ⟨0,0⟩⟩) word (by decide)

theorem cap_access
    (ix : Index (nextRoots T hn) N v O)
    (word : O.w=P++(List.replicate 113 a).flatten++Q)
    (maximal : HeavyCap T hn O.w P.length a.length q)
    (rich : Square.Rich (nextRoots T hn) O.w q I)
    (short : I.width < a.length+q)
    (l : P.length+3*a.length ≤ I.start)
    (u : I.start+7*a.length ≤ P.length+113*a.length) :
    ∃ t, On N t ∧ I = O.s t ∧ q = v t := by
  let L := I.start-3*a.length
  have wide := rich.width
  have hl : P.length ≤ L := by unfold L;omega
  have hr : L+10*a.length ≤ P.length+113*a.length := by unfold L;omega
  have here : Orbit.inner L a.length I := by
    unfold Orbit.inner Span.stop L;omega
  have best := Orbit.top rich here (fun d J rj jt => maximal _ _ rj
      (hl.trans_lt jt.1) (jt.2.trans_le hr))
  let prev : Span := ⟨I.start-a.length,I.width⟩
  let next : Span := ⟨I.start+a.length,I.width⟩
  have low : Square.Rich (nextRoots T hn) O.w q prev :=
    (cap_slide word).symm.rich rich (by omega) (by unfold Span.stop;omega) (by simp only [prev];omega) rfl
  have high : Square.Rich (nextRoots T hn) O.w q next :=
    (cap_slide word).rich rich (by omega) (by unfold Span.stop;omega) (by simp only [next];omega) rfl
  obtain ⟨t,on,e,s⟩ := ix.essential rich (best.core rich here
    ⟨⟨_,_,low,by simp only [prev,L];omega,by simp only [prev];omega⟩,
      ⟨_,_,high,by simp only [next];omega,by simp only [next,Span.stop,L];omega⟩⟩)
  exact ⟨_,on,e.symm,s.symm⟩

#print axioms cap_access
end Burnside253.Paths.WindowTurn
