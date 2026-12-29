-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextShiftCount

/-! Geometry of exactly one strict phase in a tenth power. The
two uncovered margins are positive and at most one word period. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span)
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W : Wd m}


namespace StrictShift
variable (ss : StrictShift Y v K F.length W.length t u 1)
include ss

theorem same_phase (lo : t ≤ j) (hi : j ≤ u) :
    (Y.s j).start = (Y.s t).start+(j-t)*W.length ∧
    (Y.s j).width = (Y.s t).width ∧ v j = v t := by
  induction j,lo using Nat.le_induction with
  | base => simp
  | succ j lo ih =>
    obtain ⟨d,w,p⟩ := ih (by omega)
    obtain ⟨st,wd,per⟩ := ss.move j lo hi
    rw [st,d,wd,w,per,p,show j+1-t=j-t+1 by omega,Nat.succ_mul,Nat.add_assoc]
    exact ⟨rfl,rfl,rfl⟩

theorem ten_bound : u ≤ t+9 := by
  by_contra! big
  have lo := ss.first.2.1
  have e := ((ss.range (t+10)) ⟨by omega,by omega⟩).2.2
  have st := (ss.same_phase (j:=t+10) (by omega) (by omega)).1
  rw [Nat.add_sub_cancel_left] at st
  unfold Span.stop at e
  omega

theorem phase_width (il : Index (nextRoots T one) K v Y) :
    (Y.s t).width < W.length+v t := by
  have ht := ss.first.1
  have hu := ((ss.range (t+1)) ⟨by omega,ss.room⟩).1
  obtain ⟨a,hitA,sa,pa⟩ := il.label ht
  obtain ⟨b,hitB,sb,pb⟩ := il.label hu
  have ba : Square.Bar (nextRoots T one) Y.w (v t) (Y.s t) := by
    rw [sa,pa];exact Square.marked_bar hitA
  have bb : Square.Bar (nextRoots T one) Y.w (v (t+1)) (Y.s (t+1)) := by
    rw [sb,pb];exact Square.marked_bar hitB
  obtain ⟨_,x,cx,px,rx⟩ := ba
  obtain ⟨_,z,cz,pz,rz⟩ := bb
  obtain ⟨s,e⟩ := il.strict ht hu (by omega)
  obtain ⟨move,_,same⟩ := ss.move t le_rfl ss.room
  have ov := (rx.ordered_overlap rz cx cz s e).2.2.2 (by omega)
  unfold Span.stop at ov
  omega

theorem margins :
    let l := (Y.s t).start - F.length
    let d := F.length+10*W.length - (Y.s u).stop
    0 < l ∧ l ≤ W.length ∧ 0 < d ∧ d ≤ W.length ∧
      l+d+(Y.s t).width+(u-t)*W.length = 10*W.length := by
  dsimp only
  have l := ss.first.2.1
  have lo := ss.lo
  have r' := ss.last.2.2
  have r := ss.hi
  have b := ss.room
  obtain ⟨st,w,_⟩ := ss.same_phase (j:=u) (by omega) le_rfl
  unfold Span.stop at r' r ⊢
  omega

end StrictShift
end Burnside253.Paths.Track

