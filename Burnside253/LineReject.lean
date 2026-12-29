-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.LineAnchor
import Burnside253.UnitReject
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}

theorem opposed_impossible [Stable T] (mix : Mix T)
    (prep : Prepared T hn L E R U M V D)
    (lb : 195 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft D L F) (mr : ¬ ReachesRight D R G)
    (structured : SplitCenter (nextRoots T hn) M)
    (opp : Opposed T a) (ha : NewFree T a)
    (word : D=P++(List.replicate 112 a).flatten++Q)
    (late : P.length+92*a.length ≤ F.length) (early : F.length ≤ P.length+94*a.length)
    (room : F.length+8*a.length+G.length ≤ D.length) : False := by
  obtain ⟨c,W,Y,hc,gx,gy,fx,fy,wide,long⟩ := opp.lane
  have can := (TailChart.fixed_strip (by omega)
    (show D ∈ Decided.fixedWords T from prep.fixed)).1
  have hit : ten a <:+: D :=
    (TowerFull.pow_prefix_le (a:=a) (show 10≤112 by decide)).isInfix.trans
      (by rw [word];exact List.infix_append _ _ _)
  have short := splice_overlap hn (D:=withRoots T) rfl ha.1 ha.2.2 can hit
      ((Selection.root_iff hn).mpr hc) fx gx
  obtain ⟨I,bar,len,w,st,en⟩ := first_bar (hn:=hn) hc (by omega) fy gy long fx gx wide word
  obtain ⟨J,b,thick,size,after,under,above⟩ := align_bar word late early bar len w st
    (by unfold Span.stop at en;omega)
  obtain ⟨L₁,V₁,R₁,e,l,v,good⟩ := power_frame (i:=J.start-1) hn ha word
    ⟨112,List.infix_refl _⟩ (by omega) (by rw [length_flatten_replicate];omega)
  exact Prepared.reject_anchored (.inl mix) prep lb left right pre suf ml mr
    (by rw [v];exact room) e good structured b thick (by omega) under (by rw [v];exact above)
    (by unfold Span.stop;omega)

#print axioms opposed_impossible
end Burnside253.Paths.WindowTurn
