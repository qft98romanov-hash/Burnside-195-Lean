-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CapThrow
import Burnside253.CapThin
import Burnside253.UnitReject
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}

set_option maxHeartbeats 1500000 in
theorem no_rich_inside [Stable T] (mix : Mix T)
    (prep : Prepared T hn L E R U M V D)
    (lb : 195 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft D L F) (mr : ¬ ReachesRight D R G)
    (structured : SplitCenter (nextRoots T hn) M)
    (ha : NewFree T a)
    (word : D=P++(List.replicate 113 a).flatten++Q)
    (late : P.length+92*a.length ≤ F.length) (early : F.length ≤ P.length+94*a.length)
    (room : F.length+8*a.length+G.length ≤ D.length) :
    ¬∃ q I, Square.Rich (nextRoots T hn) D q I ∧ P.length < I.start ∧ I.stop < P.length+113*a.length := by
  rintro ⟨q,I,ri,l,h⟩
  obtain ⟨r,K,rk,lo,hi,top⟩ := heavy_cap ri l h
  have short := cap_short ha word rk lo hi
  obtain ⟨J,rj,small,beg,under,above⟩ := align_cap word late early rk short lo hi
  rcases lt_or_ge (J.width+1) a.length with thin|broad
  · have pos := ha.1.length_pos
    obtain ⟨L₁,V₁,R₁,e,l,v,good⟩ := power_frame (i:=J.start-1) hn ha word
      ⟨113,List.infix_refl _⟩ (by omega) (by rw [length_flatten_replicate];omega)
    have maximal (d : ℕ) (I : Span) (hit : Square.Rich (nextRoots T hn) D d I)
        (inner : Orbit.inner L₁.length V₁.length I) : d ≤ r := by
      unfold Orbit.inner at inner
      exact top _ _ hit (by omega) (by omega)
    exact Prepared.reject_cap_thin (.inl mix) prep lb left right pre suf ml mr
      (by rw [v];exact room) e good structured rj maximal (by omega) under
      (by rw [v];exact above) (by unfold Span.stop;omega)
  exact Prepared.reject_long_cap (.inl mix) prep lb left right pre suf ml mr room word
    structured rj top broad small beg under above early

#print axioms no_rich_inside
end Burnside253.Paths.WindowTurn
